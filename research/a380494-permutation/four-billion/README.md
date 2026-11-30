# Prime order in the first four billion terms of A380494

The first 4,000,000,000 terms contain every prime up to 89, in increasing order. The primes 79, 83 and 89 first occur at indices 320,594,796, 1,354,863,937 and 2,909,471,609, respectively. The next term is 8,568,638,874. The order of all primes remains open. The separate [permutation assertion](https://github.com/Brean0/open-math-agents/blob/8bcb7f7a662a91fb175c43ed69aa178ac1d39248/research/a380494-permutation/BaseGeneral.lean) has a Lean proof in every integer base.

One computation stores a membership bit for each value. A second reconstructs each block from the greatest value selected for each driver d. Every positive multiple of d at most that value has already been used. Conversely each used number after the initial 1 was selected by a driver, so these progressions recover the full set. The two programs agree on every first digit sum and prime, every saved checkpoint and the final state. The block method uses about 5.6 MiB resident memory for this run.

Compile the low-memory program with a C++20 compiler and use an initially nonexistent state file, for example `c++ -O3 -std=c++20 blocks.cpp -o blocks && ./blocks run checkpoint.bin 4000000000`. The complete milestone output is in [full.log](full.log).
