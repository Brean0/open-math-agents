#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Table = std::array<U, 192>;
namespace fs = std::filesystem;
constexpr U MaxSteps = std::numeric_limits<U>::max() / 256 - 1;
constexpr U BlockBits = 1u << 16;
constexpr unsigned BlockWords = BlockBits / 64;
constexpr unsigned Ways = 4;
constexpr U NoBlock = std::numeric_limits<U>::max();
static_assert(std::endian::native == std::endian::little);

struct State {
    U processed = 0, term = 1, maximum = 1;
    Table cursor{}, first{};
};
static_assert(sizeof(State) == 387 * sizeof(U));

U integer(const char *s) {
    U n = 0;
    auto end = s + std::strlen(s);
    auto [p, ec] = std::from_chars(s, end, n);
    if (ec != std::errc{} || p != end) throw std::runtime_error("invalid unsigned integer");
    return n;
}

const std::array<unsigned char, 10000> digits = [] {
    std::array<unsigned char, 10000> s{};
    for (unsigned i = 1; i < s.size(); ++i) s[i] = s[i / 10] + i % 10;
    return s;
}();

unsigned digit_sum(U x) {
    unsigned s = 0;
    while (x >= 10000) {
        s += digits[x % 10000];
        x /= 10000;
    }
    return s + digits[x];
}

bool prime(unsigned p) {
    if (p < 2) return false;
    for (unsigned d = 2; d * d <= p; ++d) if (p % d == 0) return false;
    return true;
}

unsigned largest_prime(const State &s) {
    unsigned p = 0;
    for (unsigned i = 1; i < s.first.size(); ++i)
        if (s.first[i] && prime(i + 1)) p = i + 1;
    return p;
}

void validate(const State &s) {
    if (s.processed > MaxSteps || s.maximum > 1 + 192 * s.processed ||
        s.processed + 1 > s.maximum || s.term == 0 || s.term > s.maximum ||
        s.cursor[0] || s.cursor[1] || s.first[0] || s.first.back())
        throw std::runtime_error("invalid checkpoint bounds");
    if (s.processed == 0 ? s.term != 1 : s.first[1] != 1 || s.term == 1)
        throw std::runtime_error("invalid initial state");
    U limit = 1;
    bool found = s.term == 1;
    for (unsigned d = 2; d < s.cursor.size(); ++d) {
        auto c = s.cursor[d], f = s.first[d - 1];
        if (c % d || f > s.processed || bool(c) != bool(f))
            throw std::runtime_error("invalid digit first or driver cursor");
        limit = std::max(limit, c);
        found |= c == s.term;
    }
    if (limit != s.maximum || !found) throw std::runtime_error("inconsistent checkpoint maximum or term");
}

U checksum(const State &s) {
    U h = 14695981039346656037ULL;
    auto bytes = reinterpret_cast<const unsigned char*>(&s);
    for (std::size_t i = 0; i < sizeof(s); ++i) h = (h ^ bytes[i]) * 1099511628211ULL;
    return h;
}

constexpr U Magic = 38049402;
void save(const fs::path &path, const State &s) {
    validate(s);
    const auto tmp = path.string() + ".new";
    std::ofstream out(tmp, std::ios::binary | std::ios::trunc);
    out.exceptions(std::ios::failbit | std::ios::badbit);
    U hash = checksum(s);
    out.write(reinterpret_cast<const char*>(&Magic), sizeof(U));
    out.write(reinterpret_cast<const char*>(&s), sizeof(s));
    out.write(reinterpret_cast<const char*>(&hash), sizeof(U));
    out.close();
    fs::rename(tmp, path);
}

State load(const fs::path &path) {
    if (fs::file_size(path) != sizeof(State) + 2 * sizeof(U)) throw std::runtime_error("wrong compact checkpoint size");
    std::ifstream in(path, std::ios::binary);
    in.exceptions(std::ios::failbit | std::ios::badbit);
    U magic, hash;
    State s;
    in.read(reinterpret_cast<char*>(&magic), sizeof(U));
    in.read(reinterpret_cast<char*>(&s), sizeof(s));
    in.read(reinterpret_cast<char*>(&hash), sizeof(U));
    if (magic != Magic || hash != checksum(s)) throw std::runtime_error("bad checkpoint format or checksum");
    validate(s);
    return s;
}

State import_legacy(const fs::path &path, U expected_n, U expected_term) {
    // Match extension/scan.cpp's native little-endian, six-word header and tables.
    struct Legacy { U format, n, term, previous, maximum, max_prime; Table cursor, first; } h;
    static_assert(sizeof(h) == 390 * sizeof(U));
    std::ifstream in(path, std::ios::binary);
    in.exceptions(std::ios::failbit | std::ios::badbit);
    in.read(reinterpret_cast<char*>(&h), sizeof(h));
    if (h.format != 38049401 || h.n != expected_n || h.term != expected_term)
        throw std::runtime_error("legacy format, transition count or next term mismatch");
    State s{h.n, h.term, h.maximum, h.cursor, h.first};
    validate(s);
    if (largest_prime(s) != h.max_prime ||
        (h.n && (!h.previous || h.previous > h.maximum || h.cursor[digit_sum(h.previous) + 1] != h.term)))
        throw std::runtime_error("inconsistent legacy header");
    const U size = fs::file_size(path);
    if (size < sizeof(h) || (size - sizeof(h)) % 8 || (size - sizeof(h)) / 8 <= s.maximum / 64)
        throw std::runtime_error("incomplete legacy bitmap");
    for (U v : {U(1), h.term, h.maximum}) {
        U word;
        in.seekg(sizeof(h) + (v / 64) * sizeof(U));
        in.read(reinterpret_cast<char*>(&word), sizeof(U));
        if ((word & (U(1) << (v % 64))) == 0) throw std::runtime_error("legacy membership check failed");
    }
    return s;
}

struct Slot {
    U id = NoBlock;
    std::array<U, BlockWords> bits{};
};

class BlockCache {
    std::vector<Slot> slots;
    std::vector<unsigned> victim;
    std::array<Slot*, 192> recent{};
    // A periodic machine-word mask for all multiples of each small driver.
    std::array<std::array<U, 64>, 65> masks{};

    void fill(Slot &slot, U id, const Table &cursor) {
        ++rebuilds;
        slot.bits.fill(0);
        const U base = id * BlockBits;
        if (base == 0) slot.bits[0] = 2;  // The seed 1 is the only non-driven selection.
        std::array<bool, 192> redundant{};
        for (unsigned d = 2; d < cursor.size(); ++d) {
            U limit = cursor[d];
            if (!limit || limit < base || redundant[d]) continue;
            if (limit >= base + BlockBits - 1)
                for (unsigned k = 2 * d; k < redundant.size(); k += d) redundant[k] = true;
            const unsigned end = static_cast<unsigned>(std::min<U>(limit - base + 1, BlockBits));
            unsigned start = 0;
            if (d <= 64) {
                unsigned words = end / 64;
                unsigned phase = (base / 64) % d;
                for (unsigned w = 0; w < words;) {
                    unsigned count = std::min(d - phase, words - w);
                    for (unsigned j = 0; j < count; ++j) slot.bits[w+j] |= masks[d][phase+j];
                    w += count;
                    phase = 0;
                }
                start = words * 64;
            }
            const unsigned first = start + (d - (base + start) % d) % d;
            for (unsigned off = first; off < end; off += d) slot.bits[off / 64] |= U(1) << (off % 64);
        }
        if (base == 0) slot.bits[0] &= ~U(1);  // Only positive multiples belong to the history.
        slot.id = id;
    }

    Slot &get(U id, unsigned d, const Table &cursor) {
        Slot *last = recent[d];
        if (last && last->id == id) return *last;
        const U set = (id ^ (id >> 11)) & (victim.size() - 1);
        Slot *group = slots.data() + Ways * set;
        for (unsigned i = 0; i < Ways; ++i)
            if (group[i].id == id) { recent[d] = group + i; return group[i]; }
        Slot *item = group + victim[set];
        victim[set] = (victim[set] + 1) % Ways;
        fill(*item, id, cursor);
        recent[d] = item;
        return *item;
    }

public:
    U rebuilds = 0;
    explicit BlockCache(U count) : slots(count), victim(count / Ways) {
        for (unsigned d = 2; d <= 64; ++d)
            for (unsigned w = 0; w < d; ++w)
                for (unsigned j = (d - (64 * w) % d) % d; j < 64; j += d) masks[d][w] |= U(1) << j;
    }

    U select(unsigned d, Table &cursor) {
        U x = cursor[d] + d;
        for (;;) {
            U id = x / BlockBits, base = id * BlockBits;
            Slot &slot = get(id, d, cursor);
            unsigned off = static_cast<unsigned>(x - base);
            for (; off < BlockBits; off += d) {
                U flag = U(1) << (off % 64);
                U &word = slot.bits[off / 64];
                if (!(word & flag)) {
                    word |= flag;
                    cursor[d] = base + off;
                    return cursor[d];
                }
            }
            x = base + off;
        }
    }
};

void summary(const State &s, unsigned p) {
    std::cout << "terms " << s.processed << " max " << s.maximum << " next " << s.term << " prime max " << p << std::endl;
}

int main(int argc, char **argv) try {
    if (argc == 6 && std::string(argv[1]) == "import") {
        if (fs::exists(argv[3])) throw std::runtime_error("import destination already exists");
        State s = import_legacy(argv[2], integer(argv[4]), integer(argv[5]));
        save(argv[3], s);
        summary(s, largest_prime(s));
        return 0;
    }
    if (argc < 4 || argc > 6 || std::string(argv[1]) != "run")
        throw std::runtime_error("usage: scan run STATE TARGET [BLOCKS [REPORT_EVERY]] | scan import LEGACY NEW_STATE EXPECT_N EXPECT_NEXT");
    fs::path path = argv[2];
    U target = integer(argv[3]), count = argc >= 5 ? integer(argv[4]) : 512;
    U interval = argc >= 6 ? integer(argv[5]) : 250000000ULL;
    if (target > MaxSteps || count < Ways || count > 16384 || !std::has_single_bit(count) || interval == 0)
        throw std::runtime_error("invalid target, block count (power of two, 4..16384), or reporting interval");
    const bool resuming = fs::exists(path);
    State s = resuming ? load(path) : State{};
    if (target < s.processed) throw std::runtime_error("target precedes checkpoint");
    unsigned p = largest_prime(s);
    if (target == s.processed) {
        if (!resuming) save(path, s);
        summary(s, p);
        return 0;
    }
    BlockCache cache(count);
    while (s.processed < target) {
        U stop = s.processed + std::min(interval - s.processed % interval, target - s.processed);
        while (s.processed < stop) {
            unsigned sum = digit_sum(s.term), d = sum + 1;
            U n = ++s.processed;
            if (!s.first[sum]) {
                s.first[sum] = n;
                std::cout << "DIGIT " << sum << " index " << n << " value " << s.term << std::endl;
                if (prime(d)) {
                    if (p > d) std::cout << "PRIME INVERSION " << p << " before " << d << std::endl;
                    std::cout << "PRIME " << d << " index " << n + 1 << std::endl;
                    p = std::max(p, d);
                }
            }
            s.term = cache.select(d, s.cursor);
            s.maximum = std::max(s.maximum, s.term);
        }
        save(path, s);
        summary(s, p);
    }
    std::cerr << "block rebuilds " << cache.rebuilds << ", bitmap cache bytes " << count * (BlockBits / 8) << '\n';
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
