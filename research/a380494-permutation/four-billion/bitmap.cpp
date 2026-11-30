#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Table = std::array<U, 192>;

struct Snapshot {
    U format = 38049401, processed = 0, term = 1, previous = 0, maximum = 1, largestPrime = 0;
    Table cursor{}, first{};
};

bool is_prime(U n) {
    if (n < 2) return false;
    for (U i = 2; i * i <= n; ++i) if (n % i == 0) return false;
    return true;
}

void save(const std::string &path, const Snapshot &s, const std::vector<U> &used) {
    std::string temp = path + ".new";
    std::ofstream f(temp, std::ios::binary);
    f.exceptions(std::ios::failbit | std::ios::badbit);
    f.write(reinterpret_cast<const char*>(&s), sizeof(s));
    f.write(reinterpret_cast<const char*>(used.data()), used.size() * sizeof(U));
    f.close();
    std::filesystem::rename(temp, path);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const U limit = std::stoull(argv[1]);
    const std::string path = argv[2];
    Snapshot s;
    std::vector<U> used(1, U(1) << 1);
    if (std::filesystem::exists(path)) {
        U size = std::filesystem::file_size(path);
        if (size <= sizeof(s) || (size - sizeof(s)) % sizeof(U)) throw std::runtime_error("checkpoint size");
        used.resize((size - sizeof(s)) / sizeof(U));
        std::ifstream f(path, std::ios::binary);
        f.exceptions(std::ios::failbit | std::ios::badbit);
        f.read(reinterpret_cast<char*>(&s), sizeof(s));
        f.read(reinterpret_cast<char*>(used.data()), used.size() * sizeof(U));
        if (s.format != 38049401 || s.term / 64 >= used.size() || !(used[s.term/64] & (U(1) << (s.term%64))))
            throw std::runtime_error("checkpoint header");
    }
    std::array<unsigned,10000> sums{};
    for (unsigned v = 1; v < sums.size(); ++v) sums[v] = sums[v/10] + v%10;
    auto digitsum = [&](U x) {
        unsigned t = 0;
        do { t += sums[x%10000]; x /= 10000; } while (x);
        return t;
    };

    while (s.processed < limit) {
        U n = s.processed + 1, digit = digitsum(s.term), d = digit + 1;
        if (!s.first[digit]) {
            s.first[digit] = n;
            std::cout << "DIGIT " << digit << " index " << n << " value " << s.term << std::endl;
            if (is_prime(d)) {
                if (s.largestPrime > d) std::cout << "PRIME INVERSION " << s.largestPrime << " before " << d << std::endl;
                std::cout << "PRIME " << d << " index " << n+1 << std::endl;
                s.largestPrime = std::max(s.largestPrime, d);
            }
        }
        U &candidate = s.cursor[d];
        if (candidate == 0) candidate = d;
        while (candidate/64 < used.size() && (used[candidate/64] & (U(1) << (candidate%64)))) candidate += d;
        if (candidate/64 >= used.size()) used.resize(std::max<U>(candidate/64+1, used.size()+used.size()/8+1024));
        used[candidate/64] |= U(1) << (candidate%64);
        s.previous = s.term;
        s.term = candidate;
        s.maximum = std::max(s.maximum, candidate);
        s.processed = n;
        const U interval = n <= 1000000000 ? 250000000ULL : 1000000000ULL;
        if (n == 50000000 || n%interval == 0 || n == limit) {
            save(path, s, used);
            std::cout << "terms " << n << " max " << s.maximum << " next " << s.term << " prime max " << s.largestPrime << std::endl;
        }
    }
}
