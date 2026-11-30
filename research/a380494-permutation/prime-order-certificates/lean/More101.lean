import GeneralRows

/-! Finite arithmetic certificate for the prime 101 in OEIS A380494.
The rows (driver, cutoff, intermediate driver, witness) are copied from
`bounds.tsv`. All finite decisions use the Lean kernel. -/

namespace DigitMultiple.Certificate.Extended

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

def scope101 : Scope := ⟨101, 112, [101, 104, 105, 107, 108, 110, 111]⟩

private def row101 : ℕ → TableRow
  | 2 => ⟨2, 299999999998, 0, 299999999998⟩
  | 3 => ⟨3, 202244787912, 49, 399999989998⟩
  | 4 => ⟨4, 399999999988, 0, 399999999988⟩
  | 5 => ⟨5, 599999999995, 0, 599999999995⟩
  | 6 => ⟨6, 409058881572, 58, 389999999998⟩
  | 7 => ⟨7, 389998999999, 0, 389998999999⟩
  | 8 => ⟨8, 499999999888, 0, 499999999888⟩
  | 9 => ⟨9, 283997290401, 55, 599999999995⟩
  | 10 => ⟨10, 1797267820630, 59, 299999999899⟩
  | 11 => ⟨11, 559999999999, 0, 559999999999⟩
  | 12 => ⟨12, 750029397168, 58, 389999999998⟩
  | 13 => ⟨13, 388999999999, 0, 388999999999⟩
  | 14 => ⟨14, 389999999998, 0, 389999999998⟩
  | 15 => ⟨15, 958349702055, 58, 389999999998⟩
  | 16 => ⟨16, 499999999888, 0, 499999999888⟩
  | 17 => ⟨17, 389998999999, 0, 389998999999⟩
  | 18 => ⟨18, 554857815024, 55, 599999999995⟩
  | 19 => ⟨19, 299999899999, 0, 299999899999⟩
  | 20 => ⟨20, 2999999999980, 0, 2999999999980⟩
  | 21 => ⟨21, 1267679921214, 58, 389999999998⟩
  | 22 => ⟨22, 569999999998, 0, 569999999998⟩
  | 23 => ⟨23, 299999899999, 0, 299999899999⟩
  | 24 => ⟨24, 1467522803784, 58, 389999999998⟩
  | 25 => ⟨25, 799999999975, 0, 799999999975⟩
  | 26 => ⟨26, 399998999998, 0, 399998999998⟩
  | 27 => ⟨27, 816943637331, 55, 599999999995⟩
  | 28 => ⟨28, 498999999988, 0, 498999999988⟩
  | 29 => ⟨29, 389999999998, 0, 389999999998⟩
  | 30 => ⟨30, 2022447879120, 49, 399999989998⟩
  | 31 => ⟨31, 299999899999, 0, 299999899999⟩
  | 32 => ⟨32, 599999989888, 0, 599999989888⟩
  | 33 => ⟨33, 1963139482623, 58, 389999999998⟩
  | 34 => ⟨34, 399999999988, 0, 399999999988⟩
  | 35 => ⟨35, 699899999995, 0, 699899999995⟩
  | 36 => ⟨36, 1109294446248, 55, 599999999995⟩
  | 37 => ⟨37, 1369999999999, 0, 1369999999999⟩
  | 38 => ⟨38, 498999998998, 0, 498999998998⟩
  | 39 => ⟨39, 2289758021733, 58, 389999999998⟩
  | 40 => ⟨40, 3999999999880, 0, 3999999999880⟩
  | 41 => ⟨41, 497899999999, 0, 497899999999⟩
  | 42 => ⟨42, 2487197124930, 58, 389999999998⟩
  | 43 => ⟨43, 299999999998, 0, 299999999998⟩
  | 44 => ⟨44, 589999999996, 0, 589999999996⟩
  | 45 => ⟨45, 1403945358840, 55, 599999999995⟩
  | 46 => ⟨46, 498999899998, 0, 498999899998⟩
  | 47 => ⟨47, 399899998999, 0, 399899998999⟩
  | 48 => ⟨48, 2818295614416, 58, 389999999998⟩
  | 49 => ⟨49, 399999989998, 0, 399999989998⟩
  | 50 => ⟨50, 5999999999950, 0, 5999999999950⟩
  | 51 => ⟨51, 2947855230552, 58, 389999999998⟩
  | 52 => ⟨52, 589899999988, 0, 589899999988⟩
  | 53 => ⟨53, 389999999998, 0, 389999999998⟩
  | 54 => ⟨54, 1640179714464, 55, 599999999995⟩
  | 55 => ⟨55, 599999999995, 0, 599999999995⟩
  | 56 => ⟨56, 599899999888, 0, 599899999888⟩
  | 57 => ⟨57, 3301937371569, 58, 389999999998⟩
  | 58 => ⟨58, 389999999998, 0, 389999999998⟩
  | 59 => ⟨59, 299999999899, 0, 299999999899⟩
  | 60 => ⟨60, 4090588815720, 58, 389999999998⟩
  | 61 => ⟨61, 389999989999, 0, 389999989999⟩
  | 62 => ⟨62, 589989899998, 0, 589989899998⟩
  | 63 => ⟨63, 1921429427274, 55, 599999999995⟩
  | 64 => ⟨64, 599999989888, 0, 599999989888⟩
  | 65 => ⟨65, 699989999995, 0, 699989999995⟩
  | 66 => ⟨66, 3895482103194, 58, 389999999998⟩
  | 67 => ⟨67, 389998999999, 0, 389998999999⟩
  | 68 => ⟨68, 399999999988, 0, 399999999988⟩
  | 69 => ⟨69, 3964556460207, 58, 389999999998⟩
  | 70 => ⟨70, 3899989999990, 0, 3899989999990⟩
  | 71 => ⟨71, 398999989999, 0, 398999989999⟩
  | 72 => ⟨72, 2203182269928, 55, 599999999995⟩
  | 73 => ⟨73, 499998889999, 0, 499998889999⟩
  | 74 => ⟨74, 2369999999998, 0, 2369999999998⟩
  | 75 => ⟨75, 4704724566750, 58, 389999999998⟩
  | 76 => ⟨76, 589999989988, 0, 589999989988⟩
  | 77 => ⟨77, 589897999999, 0, 589897999999⟩
  | 78 => ⟨78, 4505162874186, 58, 389999999998⟩
  | 79 => ⟨79, 489979999999, 0, 489979999999⟩
  | 80 => ⟨80, 4999999998880, 0, 4999999998880⟩
  | 81 => ⟨81, 2467643853411, 55, 599999999995⟩
  | 82 => ⟨82, 699779999998, 0, 699779999998⟩
  | 83 => ⟨83, 379999999999, 0, 379999999999⟩
  | 84 => ⟨84, 4841126925852, 58, 389999999998⟩
  | 85 => ⟨85, 699899999995, 0, 699899999995⟩
  | 86 => ⟨86, 299999999998, 0, 299999999998⟩
  | 87 => ⟨87, 4994231900277, 58, 389999999998⟩
  | 88 => ⟨88, 599999999896, 0, 599999999896⟩
  | 89 => ⟨89, 399898999999, 0, 399898999999⟩
  | 90 => ⟨90, 2839972904010, 55, 599999999995⟩
  | 91 => ⟨91, 599599999999, 0, 599599999999⟩
  | 92 => ⟨92, 499998999988, 0, 499998999988⟩
  | 93 => ⟨93, 5328139249119, 58, 389999999998⟩
  | 94 => ⟨94, 588899999998, 0, 588899999998⟩
  | 95 => ⟨95, 699899999995, 0, 699899999995⟩
  | 96 => ⟨96, 5518500896064, 58, 389999999998⟩
  | 97 => ⟨97, 399999989989, 0, 399999989989⟩
  | 98 => ⟨98, 399999989998, 0, 399999989998⟩
  | 99 => ⟨99, 2998052160444, 55, 599999999995⟩
  | 100 => ⟨100, 17972678206300, 59, 299999999899⟩
  | 102 => ⟨102, 5855213588070, 58, 389999999998⟩
  | 103 => ⟨103, 489989999998, 0, 489989999998⟩
  | 106 => ⟨106, 389999999998, 0, 389999999998⟩
  | 109 => ⟨109, 498899998999, 0, 498899998999⟩
  | 112 => ⟨112, 599899999888, 0, 599899999888⟩
  | _ => ⟨0, 0, 0, 0⟩

private theorem c2 : checked scope101 (row101 2) = true := by decide +kernel
private theorem c3 : checked scope101 (row101 3) = true := by decide +kernel
private theorem c4 : checked scope101 (row101 4) = true := by decide +kernel
private theorem c5 : checked scope101 (row101 5) = true := by decide +kernel
private theorem c6 : checked scope101 (row101 6) = true := by decide +kernel
private theorem c7 : checked scope101 (row101 7) = true := by decide +kernel
private theorem c8 : checked scope101 (row101 8) = true := by decide +kernel
private theorem c9 : checked scope101 (row101 9) = true := by decide +kernel
private theorem c10 : checked scope101 (row101 10) = true := by decide +kernel
private theorem c11 : checked scope101 (row101 11) = true := by decide +kernel
private theorem c12 : checked scope101 (row101 12) = true := by decide +kernel
private theorem c13 : checked scope101 (row101 13) = true := by decide +kernel
private theorem c14 : checked scope101 (row101 14) = true := by decide +kernel
private theorem c15 : checked scope101 (row101 15) = true := by decide +kernel
private theorem c16 : checked scope101 (row101 16) = true := by decide +kernel
private theorem c17 : checked scope101 (row101 17) = true := by decide +kernel
private theorem c18 : checked scope101 (row101 18) = true := by decide +kernel
private theorem c19 : checked scope101 (row101 19) = true := by decide +kernel
private theorem c20 : checked scope101 (row101 20) = true := by decide +kernel
private theorem c21 : checked scope101 (row101 21) = true := by decide +kernel
private theorem c22 : checked scope101 (row101 22) = true := by decide +kernel
private theorem c23 : checked scope101 (row101 23) = true := by decide +kernel
private theorem c24 : checked scope101 (row101 24) = true := by decide +kernel
private theorem c25 : checked scope101 (row101 25) = true := by decide +kernel
private theorem c26 : checked scope101 (row101 26) = true := by decide +kernel
private theorem c27 : checked scope101 (row101 27) = true := by decide +kernel
private theorem c28 : checked scope101 (row101 28) = true := by decide +kernel
private theorem c29 : checked scope101 (row101 29) = true := by decide +kernel
private theorem c30 : checked scope101 (row101 30) = true := by decide +kernel
private theorem c31 : checked scope101 (row101 31) = true := by decide +kernel
private theorem c32 : checked scope101 (row101 32) = true := by decide +kernel
private theorem c33 : checked scope101 (row101 33) = true := by decide +kernel
private theorem c34 : checked scope101 (row101 34) = true := by decide +kernel
private theorem c35 : checked scope101 (row101 35) = true := by decide +kernel
private theorem c36 : checked scope101 (row101 36) = true := by decide +kernel
private theorem c37 : checked scope101 (row101 37) = true := by decide +kernel
private theorem c38 : checked scope101 (row101 38) = true := by decide +kernel
private theorem c39 : checked scope101 (row101 39) = true := by decide +kernel
private theorem c40 : checked scope101 (row101 40) = true := by decide +kernel
private theorem c41 : checked scope101 (row101 41) = true := by decide +kernel
private theorem c42 : checked scope101 (row101 42) = true := by decide +kernel
private theorem c43 : checked scope101 (row101 43) = true := by decide +kernel
private theorem c44 : checked scope101 (row101 44) = true := by decide +kernel
private theorem c45 : checked scope101 (row101 45) = true := by decide +kernel
private theorem c46 : checked scope101 (row101 46) = true := by decide +kernel
private theorem c47 : checked scope101 (row101 47) = true := by decide +kernel
private theorem c48 : checked scope101 (row101 48) = true := by decide +kernel
private theorem c49 : checked scope101 (row101 49) = true := by decide +kernel
private theorem c50 : checked scope101 (row101 50) = true := by decide +kernel
private theorem c51 : checked scope101 (row101 51) = true := by decide +kernel
private theorem c52 : checked scope101 (row101 52) = true := by decide +kernel
private theorem c53 : checked scope101 (row101 53) = true := by decide +kernel
private theorem c54 : checked scope101 (row101 54) = true := by decide +kernel
private theorem c55 : checked scope101 (row101 55) = true := by decide +kernel
private theorem c56 : checked scope101 (row101 56) = true := by decide +kernel
private theorem c57 : checked scope101 (row101 57) = true := by decide +kernel
private theorem c58 : checked scope101 (row101 58) = true := by decide +kernel
private theorem c59 : checked scope101 (row101 59) = true := by decide +kernel
private theorem c60 : checked scope101 (row101 60) = true := by decide +kernel
private theorem c61 : checked scope101 (row101 61) = true := by decide +kernel
private theorem c62 : checked scope101 (row101 62) = true := by decide +kernel
private theorem c63 : checked scope101 (row101 63) = true := by decide +kernel
private theorem c64 : checked scope101 (row101 64) = true := by decide +kernel
private theorem c65 : checked scope101 (row101 65) = true := by decide +kernel
private theorem c66 : checked scope101 (row101 66) = true := by decide +kernel
private theorem c67 : checked scope101 (row101 67) = true := by decide +kernel
private theorem c68 : checked scope101 (row101 68) = true := by decide +kernel
private theorem c69 : checked scope101 (row101 69) = true := by decide +kernel
private theorem c70 : checked scope101 (row101 70) = true := by decide +kernel
private theorem c71 : checked scope101 (row101 71) = true := by decide +kernel
private theorem c72 : checked scope101 (row101 72) = true := by decide +kernel
private theorem c73 : checked scope101 (row101 73) = true := by decide +kernel
private theorem c74 : checked scope101 (row101 74) = true := by decide +kernel
private theorem c75 : checked scope101 (row101 75) = true := by decide +kernel
private theorem c76 : checked scope101 (row101 76) = true := by decide +kernel
private theorem c77 : checked scope101 (row101 77) = true := by decide +kernel
private theorem c78 : checked scope101 (row101 78) = true := by decide +kernel
private theorem c79 : checked scope101 (row101 79) = true := by decide +kernel
private theorem c80 : checked scope101 (row101 80) = true := by decide +kernel
private theorem c81 : checked scope101 (row101 81) = true := by decide +kernel
private theorem c82 : checked scope101 (row101 82) = true := by decide +kernel
private theorem c83 : checked scope101 (row101 83) = true := by decide +kernel
private theorem c84 : checked scope101 (row101 84) = true := by decide +kernel
private theorem c85 : checked scope101 (row101 85) = true := by decide +kernel
private theorem c86 : checked scope101 (row101 86) = true := by decide +kernel
private theorem c87 : checked scope101 (row101 87) = true := by decide +kernel
private theorem c88 : checked scope101 (row101 88) = true := by decide +kernel
private theorem c89 : checked scope101 (row101 89) = true := by decide +kernel
private theorem c90 : checked scope101 (row101 90) = true := by decide +kernel
private theorem c91 : checked scope101 (row101 91) = true := by decide +kernel
private theorem c92 : checked scope101 (row101 92) = true := by decide +kernel
private theorem c93 : checked scope101 (row101 93) = true := by decide +kernel
private theorem c94 : checked scope101 (row101 94) = true := by decide +kernel
private theorem c95 : checked scope101 (row101 95) = true := by decide +kernel
private theorem c96 : checked scope101 (row101 96) = true := by decide +kernel
private theorem c97 : checked scope101 (row101 97) = true := by decide +kernel
private theorem c98 : checked scope101 (row101 98) = true := by decide +kernel
private theorem c99 : checked scope101 (row101 99) = true := by decide +kernel
private theorem c100 : checked scope101 (row101 100) = true := by decide +kernel
private theorem c102 : checked scope101 (row101 102) = true := by decide +kernel
private theorem c103 : checked scope101 (row101 103) = true := by decide +kernel
private theorem c106 : checked scope101 (row101 106) = true := by decide +kernel
private theorem c109 : checked scope101 (row101 109) = true := by decide +kernel
private theorem c112 : checked scope101 (row101 112) = true := by decide +kernel

theorem rows101 : Rows 101 (drivers scope101) := by
  constructor
  · decide +kernel
  · intro d hd
    have lim : d ∈ Finset.Icc 2 112 := (Finset.mem_sdiff.mp hd).1
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp lim
    have correct : checked scope101 (row101 d) = true := by
      interval_cases d
      · exact c2
      · exact c3
      · exact c4
      · exact c5
      · exact c6
      · exact c7
      · exact c8
      · exact c9
      · exact c10
      · exact c11
      · exact c12
      · exact c13
      · exact c14
      · exact c15
      · exact c16
      · exact c17
      · exact c18
      · exact c19
      · exact c20
      · exact c21
      · exact c22
      · exact c23
      · exact c24
      · exact c25
      · exact c26
      · exact c27
      · exact c28
      · exact c29
      · exact c30
      · exact c31
      · exact c32
      · exact c33
      · exact c34
      · exact c35
      · exact c36
      · exact c37
      · exact c38
      · exact c39
      · exact c40
      · exact c41
      · exact c42
      · exact c43
      · exact c44
      · exact c45
      · exact c46
      · exact c47
      · exact c48
      · exact c49
      · exact c50
      · exact c51
      · exact c52
      · exact c53
      · exact c54
      · exact c55
      · exact c56
      · exact c57
      · exact c58
      · exact c59
      · exact c60
      · exact c61
      · exact c62
      · exact c63
      · exact c64
      · exact c65
      · exact c66
      · exact c67
      · exact c68
      · exact c69
      · exact c70
      · exact c71
      · exact c72
      · exact c73
      · exact c74
      · exact c75
      · exact c76
      · exact c77
      · exact c78
      · exact c79
      · exact c80
      · exact c81
      · exact c82
      · exact c83
      · exact c84
      · exact c85
      · exact c86
      · exact c87
      · exact c88
      · exact c89
      · exact c90
      · exact c91
      · exact c92
      · exact c93
      · exact c94
      · exact c95
      · exact c96
      · exact c97
      · exact c98
      · exact c99
      · exact c100
      · exact ((by decide +kernel : 101 ∉ drivers scope101) hd).elim
      · exact c102
      · exact c103
      · exact ((by decide +kernel : 104 ∉ drivers scope101) hd).elim
      · exact ((by decide +kernel : 105 ∉ drivers scope101) hd).elim
      · exact c106
      · exact ((by decide +kernel : 107 ∉ drivers scope101) hd).elim
      · exact ((by decide +kernel : 108 ∉ drivers scope101) hd).elim
      · exact c109
      · exact ((by decide +kernel : 110 ∉ drivers scope101) hd).elim
      · exact ((by decide +kernel : 111 ∉ drivers scope101) hd).elim
      · exact c112
    have key : ∀ i : Fin 113, i.val ∈ drivers scope101 → (row101 i.val).d = i.val := by
      decide +kernel
    have id : (row101 d).d = d := key ⟨d, by omega⟩ hd
    obtain ⟨barrier, closed⟩ := checked_row scope101 (row101 d) correct
    rw [id] at barrier closed
    exact ⟨(row101 d).L, barrier, closed⟩

/-- Larger prime terms preceding 101 belong to this explicit list. -/
theorem larger_prime_before_101 {i j : ℕ} (hit : x j = 101) (prime : (x i).Prime)
    (large : 101 < x i) (earlier : i < j) : x i = 103 ∨ x i = 109 := by
  have mem := prime_predecessor_mem rows101 prime rfl hit earlier
  have lim : x i ∈ Finset.Icc 2 112 := (Finset.mem_sdiff.mp mem).1
  have hi := (Finset.mem_Icc.mp lim).2
  have bound : ∀ q : Fin 113, q.val ∈ drivers scope101 → q.val.Prime →
      101 < q.val → q.val = 103 ∨ q.val = 109 := by decide +kernel
  exact bound ⟨x i, by omega⟩ mem prime large

#print axioms rows101
#print axioms larger_prime_before_101

end DigitMultiple.Certificate.Extended
