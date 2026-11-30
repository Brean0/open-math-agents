import GeneralRows

/-! Finite arithmetic certificate for the prime 113 in OEIS A380494.
The rows (driver, cutoff, intermediate driver, witness) are copied from
`bounds.tsv`. All finite decisions use the Lean kernel. -/

namespace DigitMultiple.Certificate.Extended

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

def scope113 : Scope := ⟨113, 124, [113, 117, 119, 120, 122, 123]⟩

private def row113 : ℕ → TableRow
  | 2 => ⟨2, 5999999999998, 0, 5999999999998⟩
  | 3 => ⟨3, 3126985601187, 58, 6999998999998⟩
  | 4 => ⟨4, 6999999999988, 0, 6999999999988⟩
  | 5 => ⟨5, 8999999999995, 0, 8999999999995⟩
  | 6 => ⟨6, 6195321265458, 58, 6999998999998⟩
  | 7 => ⟨7, 5899999999999, 0, 5899999999999⟩
  | 8 => ⟨8, 7999999999888, 0, 7999999999888⟩
  | 9 => ⟨9, 4636914806907, 64, 8999999989888⟩
  | 10 => ⟨10, 29875232218030, 53, 5999999899999⟩
  | 11 => ⟨11, 22999999999999, 0, 22999999999999⟩
  | 12 => ⟨12, 12280349334876, 61, 6899999899999⟩
  | 13 => ⟨13, 6979999999999, 0, 6979999999999⟩
  | 14 => ⟨14, 6899999999998, 0, 6899999999998⟩
  | 15 => ⟨15, 15625318761075, 58, 6999998999998⟩
  | 16 => ⟨16, 7999999999888, 0, 7999999999888⟩
  | 17 => ⟨17, 5999998999999, 0, 5999998999999⟩
  | 18 => ⟨18, 8509290837462, 64, 8999999989888⟩
  | 19 => ⟨19, 5999999899999, 0, 5999999899999⟩
  | 20 => ⟨20, 59999999999980, 0, 59999999999980⟩
  | 21 => ⟨21, 20951570538906, 61, 6899999899999⟩
  | 22 => ⟨22, 23999999999998, 0, 23999999999998⟩
  | 23 => ⟨23, 5999999999899, 0, 5999999999899⟩
  | 24 => ⟨24, 24034933306896, 61, 6899999899999⟩
  | 25 => ⟨25, 19999999999975, 0, 19999999999975⟩
  | 26 => ⟨26, 7979999999998, 0, 7979999999998⟩
  | 27 => ⟨27, 12490775428644, 64, 8999999989888⟩
  | 28 => ⟨28, 7999989999988, 0, 7999989999988⟩
  | 29 => ⟨29, 6989989999999, 0, 6989989999999⟩
  | 30 => ⟨30, 31269856011870, 58, 6999998999998⟩
  | 31 => ⟨31, 6899999998999, 0, 6899999998999⟩
  | 32 => ⟨32, 8999999989888, 0, 8999999989888⟩
  | 33 => ⟨33, 32524775509380, 61, 6899999899999⟩
  | 34 => ⟨34, 6999999989998, 0, 6999999989998⟩
  | 35 => ⟨35, 9899999999995, 0, 9899999999995⟩
  | 36 => ⟨36, 16690768770024, 64, 8999999989888⟩
  | 37 => ⟨37, 15799999999999, 0, 15799999999999⟩
  | 38 => ⟨38, 6989999999998, 0, 6989999999998⟩
  | 39 => ⟨39, 38632147545147, 61, 6899999899999⟩
  | 40 => ⟨40, 69999999999880, 0, 69999999999880⟩
  | 41 => ⟨41, 6979999999999, 0, 6979999999999⟩
  | 42 => ⟨42, 41791542660546, 61, 6899999899999⟩
  | 43 => ⟨43, 6999989998999, 0, 6999989998999⟩
  | 44 => ⟨44, 25999999999996, 0, 25999999999996⟩
  | 45 => ⟨45, 21877660359090, 64, 8999999989888⟩
  | 46 => ⟨46, 6998999999998, 0, 6998999999998⟩
  | 47 => ⟨47, 6899999998999, 0, 6899999998999⟩
  | 48 => ⟨48, 47583657333312, 61, 6899999899999⟩
  | 49 => ⟨49, 5999999899999, 0, 5999999899999⟩
  | 50 => ⟨50, 89999999999950, 0, 89999999999950⟩
  | 51 => ⟨51, 50971579106325, 61, 6899999899999⟩
  | 52 => ⟨52, 7999899999988, 0, 7999899999988⟩
  | 53 => ⟨53, 5999999899999, 0, 5999999899999⟩
  | 54 => ⟨54, 24461270277966, 64, 8999999989888⟩
  | 55 => ⟨55, 26999999999995, 0, 26999999999995⟩
  | 56 => ⟨56, 8999899999888, 0, 8999899999888⟩
  | 57 => ⟨57, 56911266033693, 61, 6899999899999⟩
  | 58 => ⟨58, 6999998999998, 0, 6999998999998⟩
  | 59 => ⟨59, 6989999999989, 0, 6989999999989⟩
  | 60 => ⟨60, 61953212654580, 58, 6999998999998⟩
  | 61 => ⟨61, 6899999899999, 0, 6899999899999⟩
  | 62 => ⟨62, 7989999899998, 0, 7989999899998⟩
  | 63 => ⟨63, 27591962031837, 64, 8999999989888⟩
  | 64 => ⟨64, 8999999989888, 0, 8999999989888⟩
  | 65 => ⟨65, 17999999999995, 0, 17999999999995⟩
  | 66 => ⟨66, 65303497360860, 61, 6899999899999⟩
  | 67 => ⟨67, 6998999999989, 0, 6998999999989⟩
  | 68 => ⟨68, 7998999999988, 0, 7998999999988⟩
  | 69 => ⟨69, 70128931788147, 67, 6998999999989⟩
  | 70 => ⟨70, 58999999999990, 0, 58999999999990⟩
  | 71 => ⟨71, 5999998999999, 0, 5999998999999⟩
  | 72 => ⟨72, 31994601535656, 64, 8999999989888⟩
  | 73 => ⟨73, 7978999999999, 0, 7978999999999⟩
  | 74 => ⟨74, 16799999999998, 0, 16799999999998⟩
  | 75 => ⟨75, 76812541752750, 61, 6899999899999⟩
  | 76 => ⟨76, 7999999989988, 0, 7999999989988⟩
  | 77 => ⟨77, 23999899999999, 0, 23999899999999⟩
  | 78 => ⟨78, 79507110655752, 61, 6899999899999⟩
  | 79 => ⟨79, 6997999999999, 0, 6997999999999⟩
  | 80 => ⟨80, 79999999998880, 0, 79999999998880⟩
  | 81 => ⟨81, 35154560519595, 64, 8999999989888⟩
  | 82 => ⟨82, 6989999999998, 0, 6989999999998⟩
  | 83 => ⟨83, 7899799999999, 0, 7899799999999⟩
  | 84 => ⟨84, 85276573946004, 67, 6998999999989⟩
  | 85 => ⟨85, 9999999899995, 0, 9999999899995⟩
  | 86 => ⟨86, 7989999999898, 0, 7989999999898⟩
  | 87 => ⟨87, 86436540505569, 67, 6998999999989⟩
  | 88 => ⟨88, 26999999999896, 0, 26999999999896⟩
  | 89 => ⟨89, 6999999998998, 0, 6999999998998⟩
  | 90 => ⟨90, 46369148069070, 64, 8999999989888⟩
  | 91 => ⟨91, 7997899999999, 0, 7997899999999⟩
  | 92 => ⟨92, 8899989999988, 0, 8899989999988⟩
  | 93 => ⟨93, 92052971345298, 67, 6998999999989⟩
  | 94 => ⟨94, 7989989999998, 0, 7989989999998⟩
  | 95 => ⟨95, 18899999999995, 0, 18899999999995⟩
  | 96 => ⟨96, 96114052761888, 67, 6998999999989⟩
  | 97 => ⟨97, 6989999989999, 0, 6989999989999⟩
  | 98 => ⟨98, 7999899989998, 0, 7999899989998⟩
  | 99 => ⟨99, 42894521617464, 64, 8999999989888⟩
  | 100 => ⟨100, 298752322180300, 53, 5999999899999⟩
  | 101 => ⟨101, 39379999999999, 0, 39379999999999⟩
  | 102 => ⟨102, 102688332463776, 67, 6998999999989⟩
  | 103 => ⟨103, 7989999899989, 0, 7989999899989⟩
  | 104 => ⟨104, 7999999999888, 0, 7999999999888⟩
  | 105 => ⟨105, 107448710465355, 61, 6899999899999⟩
  | 106 => ⟨106, 7999898999998, 0, 7999898999998⟩
  | 107 => ⟨107, 7899999898999, 0, 7899999898999⟩
  | 108 => ⟨108, 46754196077304, 64, 8999999989888⟩
  | 109 => ⟨109, 6999998999899, 0, 6999998999899⟩
  | 110 => ⟨110, 229999999999990, 0, 229999999999990⟩
  | 111 => ⟨111, 110668493409429, 67, 6998999999989⟩
  | 112 => ⟨112, 8999899999888, 0, 8999899999888⟩
  | 114 => ⟨114, 115932439584336, 67, 6998999999989⟩
  | 115 => ⟨115, 9999999999985, 0, 9999999999985⟩
  | 116 => ⟨116, 8899999999996, 0, 8899999999996⟩
  | 118 => ⟨118, 7989989999998, 0, 7989989999998⟩
  | 121 => ⟨121, 23999999999998, 0, 23999999999998⟩
  | 124 => ⟨124, 7999989999988, 0, 7999989999988⟩
  | _ => ⟨0, 0, 0, 0⟩

private theorem c2 : checked scope113 (row113 2) = true := by decide +kernel
private theorem c3 : checked scope113 (row113 3) = true := by decide +kernel
private theorem c4 : checked scope113 (row113 4) = true := by decide +kernel
private theorem c5 : checked scope113 (row113 5) = true := by decide +kernel
private theorem c6 : checked scope113 (row113 6) = true := by decide +kernel
private theorem c7 : checked scope113 (row113 7) = true := by decide +kernel
private theorem c8 : checked scope113 (row113 8) = true := by decide +kernel
private theorem c9 : checked scope113 (row113 9) = true := by decide +kernel
private theorem c10 : checked scope113 (row113 10) = true := by decide +kernel
private theorem c11 : checked scope113 (row113 11) = true := by decide +kernel
private theorem c12 : checked scope113 (row113 12) = true := by decide +kernel
private theorem c13 : checked scope113 (row113 13) = true := by decide +kernel
private theorem c14 : checked scope113 (row113 14) = true := by decide +kernel
private theorem c15 : checked scope113 (row113 15) = true := by decide +kernel
private theorem c16 : checked scope113 (row113 16) = true := by decide +kernel
private theorem c17 : checked scope113 (row113 17) = true := by decide +kernel
private theorem c18 : checked scope113 (row113 18) = true := by decide +kernel
private theorem c19 : checked scope113 (row113 19) = true := by decide +kernel
private theorem c20 : checked scope113 (row113 20) = true := by decide +kernel
private theorem c21 : checked scope113 (row113 21) = true := by decide +kernel
private theorem c22 : checked scope113 (row113 22) = true := by decide +kernel
private theorem c23 : checked scope113 (row113 23) = true := by decide +kernel
private theorem c24 : checked scope113 (row113 24) = true := by decide +kernel
private theorem c25 : checked scope113 (row113 25) = true := by decide +kernel
private theorem c26 : checked scope113 (row113 26) = true := by decide +kernel
private theorem c27 : checked scope113 (row113 27) = true := by decide +kernel
private theorem c28 : checked scope113 (row113 28) = true := by decide +kernel
private theorem c29 : checked scope113 (row113 29) = true := by decide +kernel
private theorem c30 : checked scope113 (row113 30) = true := by decide +kernel
private theorem c31 : checked scope113 (row113 31) = true := by decide +kernel
private theorem c32 : checked scope113 (row113 32) = true := by decide +kernel
private theorem c33 : checked scope113 (row113 33) = true := by decide +kernel
private theorem c34 : checked scope113 (row113 34) = true := by decide +kernel
private theorem c35 : checked scope113 (row113 35) = true := by decide +kernel
private theorem c36 : checked scope113 (row113 36) = true := by decide +kernel
private theorem c37 : checked scope113 (row113 37) = true := by decide +kernel
private theorem c38 : checked scope113 (row113 38) = true := by decide +kernel
private theorem c39 : checked scope113 (row113 39) = true := by decide +kernel
private theorem c40 : checked scope113 (row113 40) = true := by decide +kernel
private theorem c41 : checked scope113 (row113 41) = true := by decide +kernel
private theorem c42 : checked scope113 (row113 42) = true := by decide +kernel
private theorem c43 : checked scope113 (row113 43) = true := by decide +kernel
private theorem c44 : checked scope113 (row113 44) = true := by decide +kernel
private theorem c45 : checked scope113 (row113 45) = true := by decide +kernel
private theorem c46 : checked scope113 (row113 46) = true := by decide +kernel
private theorem c47 : checked scope113 (row113 47) = true := by decide +kernel
private theorem c48 : checked scope113 (row113 48) = true := by decide +kernel
private theorem c49 : checked scope113 (row113 49) = true := by decide +kernel
private theorem c50 : checked scope113 (row113 50) = true := by decide +kernel
private theorem c51 : checked scope113 (row113 51) = true := by decide +kernel
private theorem c52 : checked scope113 (row113 52) = true := by decide +kernel
private theorem c53 : checked scope113 (row113 53) = true := by decide +kernel
private theorem c54 : checked scope113 (row113 54) = true := by decide +kernel
private theorem c55 : checked scope113 (row113 55) = true := by decide +kernel
private theorem c56 : checked scope113 (row113 56) = true := by decide +kernel
private theorem c57 : checked scope113 (row113 57) = true := by decide +kernel
private theorem c58 : checked scope113 (row113 58) = true := by decide +kernel
private theorem c59 : checked scope113 (row113 59) = true := by decide +kernel
private theorem c60 : checked scope113 (row113 60) = true := by decide +kernel
private theorem c61 : checked scope113 (row113 61) = true := by decide +kernel
private theorem c62 : checked scope113 (row113 62) = true := by decide +kernel
private theorem c63 : checked scope113 (row113 63) = true := by decide +kernel
private theorem c64 : checked scope113 (row113 64) = true := by decide +kernel
private theorem c65 : checked scope113 (row113 65) = true := by decide +kernel
private theorem c66 : checked scope113 (row113 66) = true := by decide +kernel
private theorem c67 : checked scope113 (row113 67) = true := by decide +kernel
private theorem c68 : checked scope113 (row113 68) = true := by decide +kernel
private theorem c69 : checked scope113 (row113 69) = true := by decide +kernel
private theorem c70 : checked scope113 (row113 70) = true := by decide +kernel
private theorem c71 : checked scope113 (row113 71) = true := by decide +kernel
private theorem c72 : checked scope113 (row113 72) = true := by decide +kernel
private theorem c73 : checked scope113 (row113 73) = true := by decide +kernel
private theorem c74 : checked scope113 (row113 74) = true := by decide +kernel
private theorem c75 : checked scope113 (row113 75) = true := by decide +kernel
private theorem c76 : checked scope113 (row113 76) = true := by decide +kernel
private theorem c77 : checked scope113 (row113 77) = true := by decide +kernel
private theorem c78 : checked scope113 (row113 78) = true := by decide +kernel
private theorem c79 : checked scope113 (row113 79) = true := by decide +kernel
private theorem c80 : checked scope113 (row113 80) = true := by decide +kernel
private theorem c81 : checked scope113 (row113 81) = true := by decide +kernel
private theorem c82 : checked scope113 (row113 82) = true := by decide +kernel
private theorem c83 : checked scope113 (row113 83) = true := by decide +kernel
private theorem c84 : checked scope113 (row113 84) = true := by decide +kernel
private theorem c85 : checked scope113 (row113 85) = true := by decide +kernel
private theorem c86 : checked scope113 (row113 86) = true := by decide +kernel
private theorem c87 : checked scope113 (row113 87) = true := by decide +kernel
private theorem c88 : checked scope113 (row113 88) = true := by decide +kernel
private theorem c89 : checked scope113 (row113 89) = true := by decide +kernel
private theorem c90 : checked scope113 (row113 90) = true := by decide +kernel
private theorem c91 : checked scope113 (row113 91) = true := by decide +kernel
private theorem c92 : checked scope113 (row113 92) = true := by decide +kernel
private theorem c93 : checked scope113 (row113 93) = true := by decide +kernel
private theorem c94 : checked scope113 (row113 94) = true := by decide +kernel
private theorem c95 : checked scope113 (row113 95) = true := by decide +kernel
private theorem c96 : checked scope113 (row113 96) = true := by decide +kernel
private theorem c97 : checked scope113 (row113 97) = true := by decide +kernel
private theorem c98 : checked scope113 (row113 98) = true := by decide +kernel
private theorem c99 : checked scope113 (row113 99) = true := by decide +kernel
private theorem c100 : checked scope113 (row113 100) = true := by decide +kernel
private theorem c101 : checked scope113 (row113 101) = true := by decide +kernel
private theorem c102 : checked scope113 (row113 102) = true := by decide +kernel
private theorem c103 : checked scope113 (row113 103) = true := by decide +kernel
private theorem c104 : checked scope113 (row113 104) = true := by decide +kernel
private theorem c105 : checked scope113 (row113 105) = true := by decide +kernel
private theorem c106 : checked scope113 (row113 106) = true := by decide +kernel
private theorem c107 : checked scope113 (row113 107) = true := by decide +kernel
private theorem c108 : checked scope113 (row113 108) = true := by decide +kernel
private theorem c109 : checked scope113 (row113 109) = true := by decide +kernel
private theorem c110 : checked scope113 (row113 110) = true := by decide +kernel
private theorem c111 : checked scope113 (row113 111) = true := by decide +kernel
private theorem c112 : checked scope113 (row113 112) = true := by decide +kernel
private theorem c114 : checked scope113 (row113 114) = true := by decide +kernel
private theorem c115 : checked scope113 (row113 115) = true := by decide +kernel
private theorem c116 : checked scope113 (row113 116) = true := by decide +kernel
private theorem c118 : checked scope113 (row113 118) = true := by decide +kernel
private theorem c121 : checked scope113 (row113 121) = true := by decide +kernel
private theorem c124 : checked scope113 (row113 124) = true := by decide +kernel

theorem rows113 : Rows 113 (drivers scope113) := by
  constructor
  · decide +kernel
  · intro d hd
    have lim : d ∈ Finset.Icc 2 124 := (Finset.mem_sdiff.mp hd).1
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp lim
    have correct : checked scope113 (row113 d) = true := by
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
      · exact c101
      · exact c102
      · exact c103
      · exact c104
      · exact c105
      · exact c106
      · exact c107
      · exact c108
      · exact c109
      · exact c110
      · exact c111
      · exact c112
      · exact ((by decide +kernel : 113 ∉ drivers scope113) hd).elim
      · exact c114
      · exact c115
      · exact c116
      · exact ((by decide +kernel : 117 ∉ drivers scope113) hd).elim
      · exact c118
      · exact ((by decide +kernel : 119 ∉ drivers scope113) hd).elim
      · exact ((by decide +kernel : 120 ∉ drivers scope113) hd).elim
      · exact c121
      · exact ((by decide +kernel : 122 ∉ drivers scope113) hd).elim
      · exact ((by decide +kernel : 123 ∉ drivers scope113) hd).elim
      · exact c124
    have key : ∀ i : Fin 125, i.val ∈ drivers scope113 → (row113 i.val).d = i.val := by
      decide +kernel
    have id : (row113 d).d = d := key ⟨d, by omega⟩ hd
    obtain ⟨barrier, closed⟩ := checked_row scope113 (row113 d) correct
    rw [id] at barrier closed
    exact ⟨(row113 d).L, barrier, closed⟩

/-- The prime 113 precedes every larger prime in the canonical sequence. -/
theorem prime_113_before_every_larger_prime {i j : ℕ} (hit : x i = 113)
    (prime : (x j).Prime) (large : 113 < x j) : i < j := by
  apply before_all_larger rows113 _ hit prime large
  intro q hq hp
  have lim : q ∈ Finset.Icc 2 124 := (Finset.mem_sdiff.mp hq).1
  have hi := (Finset.mem_Icc.mp lim).2
  have bound : ∀ q : Fin 125, q.val ∈ drivers scope113 → q.val.Prime →
      q.val ≤ 113 := by decide +kernel
  exact bound ⟨q, by omega⟩ hq hp

#print axioms rows113
#print axioms prime_113_before_every_larger_prime

end DigitMultiple.Certificate.Extended
