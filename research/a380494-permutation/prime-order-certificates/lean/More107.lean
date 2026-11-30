import GeneralRows

/-! Finite arithmetic certificate for the prime 107 in OEIS A380494.
The rows (driver, cutoff, intermediate driver, witness) are copied from
`bounds.tsv`. All finite decisions use the Lean kernel. -/

namespace DigitMultiple.Certificate.Extended

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

def scope107 : Scope := ⟨107, 115, [107, 110, 111, 113, 114]⟩

private def row107 : ℕ → TableRow
  | 2 => ⟨2, 842744133844, 53, 899899999999⟩
  | 3 => ⟨3, 493508919207, 58, 998999999998⟩
  | 4 => ⟨4, 999999999988, 0, 999999999988⟩
  | 5 => ⟨5, 2129671638160, 53, 899899999999⟩
  | 6 => ⟨6, 928862131674, 58, 998999999998⟩
  | 7 => ⟨7, 899899999999, 0, 899899999999⟩
  | 8 => ⟨8, 1999999999888, 0, 1999999999888⟩
  | 9 => ⟨9, 711828515520, 46, 999999998998⟩
  | 10 => ⟨10, 4159853082700, 53, 899899999999⟩
  | 11 => ⟨11, 889999999999, 0, 889999999999⟩
  | 12 => ⟨12, 1825825829352, 61, 899999999899⟩
  | 13 => ⟨13, 899899999999, 0, 899899999999⟩
  | 14 => ⟨14, 998999999998, 0, 998999999998⟩
  | 15 => ⟨15, 2403947749800, 58, 998999999998⟩
  | 16 => ⟨16, 1999999999888, 0, 1999999999888⟩
  | 17 => ⟨17, 899998999999, 0, 899998999999⟩
  | 18 => ⟨18, 1476202276404, 46, 999999998998⟩
  | 19 => ⟨19, 899998999999, 0, 899998999999⟩
  | 20 => ⟨20, 8427441338440, 53, 899899999999⟩
  | 21 => ⟨21, 2956139516841, 61, 899999999899⟩
  | 22 => ⟨22, 899999999998, 0, 899999999998⟩
  | 23 => ⟨23, 989999899999, 0, 989999899999⟩
  | 24 => ⟨24, 3477521469912, 61, 899999999899⟩
  | 25 => ⟨25, 4999999999975, 0, 4999999999975⟩
  | 26 => ⟨26, 998999999998, 0, 998999999998⟩
  | 27 => ⟨27, 2493400396005, 46, 999999998998⟩
  | 28 => ⟨28, 1989999999988, 0, 1989999999988⟩
  | 29 => ⟨29, 899989999999, 0, 899989999999⟩
  | 30 => ⟨30, 4935089192070, 58, 998999999998⟩
  | 31 => ⟨31, 998999989999, 0, 998999989999⟩
  | 32 => ⟨32, 2999999989888, 0, 2999999989888⟩
  | 33 => ⟨33, 4465670586036, 61, 899999999899⟩
  | 34 => ⟨34, 1899999989998, 0, 1899999989998⟩
  | 35 => ⟨35, 3998999999995, 0, 3998999999995⟩
  | 36 => ⟨36, 3320151331896, 46, 999999998998⟩
  | 37 => ⟨37, 3589999999999, 0, 3589999999999⟩
  | 38 => ⟨38, 999999999898, 0, 999999999898⟩
  | 39 => ⟨39, 5274948378102, 61, 899999999899⟩
  | 40 => ⟨40, 9999999999880, 0, 9999999999880⟩
  | 41 => ⟨41, 989899999999, 0, 989899999999⟩
  | 42 => ⟨42, 5727250681656, 61, 899999999899⟩
  | 43 => ⟨43, 999989999899, 0, 999989999899⟩
  | 44 => ⟨44, 999999999988, 0, 999999999988⟩
  | 45 => ⟨45, 3770439201135, 46, 999999998998⟩
  | 46 => ⟨46, 999999998998, 0, 999999998998⟩
  | 47 => ⟨47, 989999999989, 0, 989999999989⟩
  | 48 => ⟨48, 6491708442384, 61, 899999999899⟩
  | 49 => ⟨49, 989989999999, 0, 989989999999⟩
  | 50 => ⟨50, 21296716381600, 53, 899899999999⟩
  | 51 => ⟨51, 6738422318565, 61, 899999999899⟩
  | 52 => ⟨52, 1989999999988, 0, 1989999999988⟩
  | 53 => ⟨53, 899899999999, 0, 899899999999⟩
  | 54 => ⟨54, 5742323907210, 46, 999999998998⟩
  | 55 => ⟨55, 3899999999995, 0, 3899999999995⟩
  | 56 => ⟨56, 2999989999888, 0, 2999989999888⟩
  | 57 => ⟨57, 7483306643961, 61, 899999999899⟩
  | 58 => ⟨58, 998999999998, 0, 998999999998⟩
  | 59 => ⟨59, 1799899999999, 0, 1799899999999⟩
  | 60 => ⟨60, 9288621316740, 58, 998999999998⟩
  | 61 => ⟨61, 899999999899, 0, 899999999899⟩
  | 62 => ⟨62, 999998999998, 0, 999998999998⟩
  | 63 => ⟨63, 7149775917438, 73, 999999979999⟩
  | 64 => ⟨64, 2999999989888, 0, 2999999989888⟩
  | 65 => ⟨65, 3998999999995, 0, 3998999999995⟩
  | 66 => ⟨66, 8621896700670, 61, 899999999899⟩
  | 67 => ⟨67, 1989998998999, 0, 1989998998999⟩
  | 68 => ⟨68, 1999999998988, 0, 1999999998988⟩
  | 69 => ⟨69, 9010969145853, 61, 899999999899⟩
  | 70 => ⟨70, 8998999999990, 0, 8998999999990⟩
  | 71 => ⟨71, 899999999998, 0, 899999999998⟩
  | 72 => ⟨72, 8231696889264, 73, 999999979999⟩
  | 73 => ⟨73, 999999979999, 0, 999999979999⟩
  | 74 => ⟨74, 4589999999998, 0, 4589999999998⟩
  | 75 => ⟨75, 10874967456300, 61, 899999999899⟩
  | 76 => ⟨76, 2799999999988, 0, 2799999999988⟩
  | 77 => ⟨77, 899899999999, 0, 899899999999⟩
  | 78 => ⟨78, 10346865915048, 61, 899999999899⟩
  | 79 => ⟨79, 899989999999, 0, 899989999999⟩
  | 80 => ⟨80, 19999999998880, 0, 19999999998880⟩
  | 81 => ⟨81, 8412882976962, 73, 999999979999⟩
  | 82 => ⟨82, 999899999998, 0, 999899999998⟩
  | 83 => ⟨83, 1898899999999, 0, 1898899999999⟩
  | 84 => ⟨84, 11189035846716, 61, 899999999899⟩
  | 85 => ⟨85, 2999999999995, 0, 2999999999995⟩
  | 86 => ⟨86, 1899999899998, 0, 1899999899998⟩
  | 87 => ⟨87, 11487076229607, 61, 899999999899⟩
  | 88 => ⟨88, 1999999999888, 0, 1999999999888⟩
  | 89 => ⟨89, 899989999999, 0, 899989999999⟩
  | 90 => ⟨90, 7118285155200, 46, 999999998998⟩
  | 91 => ⟨91, 899899999999, 0, 899899999999⟩
  | 92 => ⟨92, 1999989999988, 0, 1999989999988⟩
  | 93 => ⟨93, 12272926169580, 61, 899999999899⟩
  | 94 => ⟨94, 1998899999998, 0, 1998899999998⟩
  | 95 => ⟨95, 4998999998995, 0, 4998999998995⟩
  | 96 => ⟨96, 12781765832064, 61, 899999999899⟩
  | 97 => ⟨97, 1979999999998, 0, 1979999999998⟩
  | 98 => ⟨98, 998999999998, 0, 998999999998⟩
  | 99 => ⟨99, 9476732899260, 73, 999999979999⟩
  | 100 => ⟨100, 41598530827000, 53, 899899999999⟩
  | 101 => ⟨101, 898999999999, 0, 898999999999⟩
  | 102 => ⟨102, 13545953792610, 61, 899999999899⟩
  | 103 => ⟨103, 999999999889, 0, 999999999889⟩
  | 104 => ⟨104, 3899999999896, 0, 3899999999896⟩
  | 105 => ⟨105, 14456939318115, 61, 899999999899⟩
  | 106 => ⟨106, 1979999999998, 0, 1979999999998⟩
  | 108 => ⟨108, 11132986818996, 73, 999999979999⟩
  | 109 => ⟨109, 1988999999998, 0, 1988999999998⟩
  | 112 => ⟨112, 2999989999888, 0, 2999989999888⟩
  | 115 => ⟨115, 4999998999895, 0, 4999998999895⟩
  | _ => ⟨0, 0, 0, 0⟩

private theorem c2 : checked scope107 (row107 2) = true := by decide +kernel
private theorem c3 : checked scope107 (row107 3) = true := by decide +kernel
private theorem c4 : checked scope107 (row107 4) = true := by decide +kernel
private theorem c5 : checked scope107 (row107 5) = true := by decide +kernel
private theorem c6 : checked scope107 (row107 6) = true := by decide +kernel
private theorem c7 : checked scope107 (row107 7) = true := by decide +kernel
private theorem c8 : checked scope107 (row107 8) = true := by decide +kernel
private theorem c9 : checked scope107 (row107 9) = true := by decide +kernel
private theorem c10 : checked scope107 (row107 10) = true := by decide +kernel
private theorem c11 : checked scope107 (row107 11) = true := by decide +kernel
private theorem c12 : checked scope107 (row107 12) = true := by decide +kernel
private theorem c13 : checked scope107 (row107 13) = true := by decide +kernel
private theorem c14 : checked scope107 (row107 14) = true := by decide +kernel
private theorem c15 : checked scope107 (row107 15) = true := by decide +kernel
private theorem c16 : checked scope107 (row107 16) = true := by decide +kernel
private theorem c17 : checked scope107 (row107 17) = true := by decide +kernel
private theorem c18 : checked scope107 (row107 18) = true := by decide +kernel
private theorem c19 : checked scope107 (row107 19) = true := by decide +kernel
private theorem c20 : checked scope107 (row107 20) = true := by decide +kernel
private theorem c21 : checked scope107 (row107 21) = true := by decide +kernel
private theorem c22 : checked scope107 (row107 22) = true := by decide +kernel
private theorem c23 : checked scope107 (row107 23) = true := by decide +kernel
private theorem c24 : checked scope107 (row107 24) = true := by decide +kernel
private theorem c25 : checked scope107 (row107 25) = true := by decide +kernel
private theorem c26 : checked scope107 (row107 26) = true := by decide +kernel
private theorem c27 : checked scope107 (row107 27) = true := by decide +kernel
private theorem c28 : checked scope107 (row107 28) = true := by decide +kernel
private theorem c29 : checked scope107 (row107 29) = true := by decide +kernel
private theorem c30 : checked scope107 (row107 30) = true := by decide +kernel
private theorem c31 : checked scope107 (row107 31) = true := by decide +kernel
private theorem c32 : checked scope107 (row107 32) = true := by decide +kernel
private theorem c33 : checked scope107 (row107 33) = true := by decide +kernel
private theorem c34 : checked scope107 (row107 34) = true := by decide +kernel
private theorem c35 : checked scope107 (row107 35) = true := by decide +kernel
private theorem c36 : checked scope107 (row107 36) = true := by decide +kernel
private theorem c37 : checked scope107 (row107 37) = true := by decide +kernel
private theorem c38 : checked scope107 (row107 38) = true := by decide +kernel
private theorem c39 : checked scope107 (row107 39) = true := by decide +kernel
private theorem c40 : checked scope107 (row107 40) = true := by decide +kernel
private theorem c41 : checked scope107 (row107 41) = true := by decide +kernel
private theorem c42 : checked scope107 (row107 42) = true := by decide +kernel
private theorem c43 : checked scope107 (row107 43) = true := by decide +kernel
private theorem c44 : checked scope107 (row107 44) = true := by decide +kernel
private theorem c45 : checked scope107 (row107 45) = true := by decide +kernel
private theorem c46 : checked scope107 (row107 46) = true := by decide +kernel
private theorem c47 : checked scope107 (row107 47) = true := by decide +kernel
private theorem c48 : checked scope107 (row107 48) = true := by decide +kernel
private theorem c49 : checked scope107 (row107 49) = true := by decide +kernel
private theorem c50 : checked scope107 (row107 50) = true := by decide +kernel
private theorem c51 : checked scope107 (row107 51) = true := by decide +kernel
private theorem c52 : checked scope107 (row107 52) = true := by decide +kernel
private theorem c53 : checked scope107 (row107 53) = true := by decide +kernel
private theorem c54 : checked scope107 (row107 54) = true := by decide +kernel
private theorem c55 : checked scope107 (row107 55) = true := by decide +kernel
private theorem c56 : checked scope107 (row107 56) = true := by decide +kernel
private theorem c57 : checked scope107 (row107 57) = true := by decide +kernel
private theorem c58 : checked scope107 (row107 58) = true := by decide +kernel
private theorem c59 : checked scope107 (row107 59) = true := by decide +kernel
private theorem c60 : checked scope107 (row107 60) = true := by decide +kernel
private theorem c61 : checked scope107 (row107 61) = true := by decide +kernel
private theorem c62 : checked scope107 (row107 62) = true := by decide +kernel
private theorem c63 : checked scope107 (row107 63) = true := by decide +kernel
private theorem c64 : checked scope107 (row107 64) = true := by decide +kernel
private theorem c65 : checked scope107 (row107 65) = true := by decide +kernel
private theorem c66 : checked scope107 (row107 66) = true := by decide +kernel
private theorem c67 : checked scope107 (row107 67) = true := by decide +kernel
private theorem c68 : checked scope107 (row107 68) = true := by decide +kernel
private theorem c69 : checked scope107 (row107 69) = true := by decide +kernel
private theorem c70 : checked scope107 (row107 70) = true := by decide +kernel
private theorem c71 : checked scope107 (row107 71) = true := by decide +kernel
private theorem c72 : checked scope107 (row107 72) = true := by decide +kernel
private theorem c73 : checked scope107 (row107 73) = true := by decide +kernel
private theorem c74 : checked scope107 (row107 74) = true := by decide +kernel
private theorem c75 : checked scope107 (row107 75) = true := by decide +kernel
private theorem c76 : checked scope107 (row107 76) = true := by decide +kernel
private theorem c77 : checked scope107 (row107 77) = true := by decide +kernel
private theorem c78 : checked scope107 (row107 78) = true := by decide +kernel
private theorem c79 : checked scope107 (row107 79) = true := by decide +kernel
private theorem c80 : checked scope107 (row107 80) = true := by decide +kernel
private theorem c81 : checked scope107 (row107 81) = true := by decide +kernel
private theorem c82 : checked scope107 (row107 82) = true := by decide +kernel
private theorem c83 : checked scope107 (row107 83) = true := by decide +kernel
private theorem c84 : checked scope107 (row107 84) = true := by decide +kernel
private theorem c85 : checked scope107 (row107 85) = true := by decide +kernel
private theorem c86 : checked scope107 (row107 86) = true := by decide +kernel
private theorem c87 : checked scope107 (row107 87) = true := by decide +kernel
private theorem c88 : checked scope107 (row107 88) = true := by decide +kernel
private theorem c89 : checked scope107 (row107 89) = true := by decide +kernel
private theorem c90 : checked scope107 (row107 90) = true := by decide +kernel
private theorem c91 : checked scope107 (row107 91) = true := by decide +kernel
private theorem c92 : checked scope107 (row107 92) = true := by decide +kernel
private theorem c93 : checked scope107 (row107 93) = true := by decide +kernel
private theorem c94 : checked scope107 (row107 94) = true := by decide +kernel
private theorem c95 : checked scope107 (row107 95) = true := by decide +kernel
private theorem c96 : checked scope107 (row107 96) = true := by decide +kernel
private theorem c97 : checked scope107 (row107 97) = true := by decide +kernel
private theorem c98 : checked scope107 (row107 98) = true := by decide +kernel
private theorem c99 : checked scope107 (row107 99) = true := by decide +kernel
private theorem c100 : checked scope107 (row107 100) = true := by decide +kernel
private theorem c101 : checked scope107 (row107 101) = true := by decide +kernel
private theorem c102 : checked scope107 (row107 102) = true := by decide +kernel
private theorem c103 : checked scope107 (row107 103) = true := by decide +kernel
private theorem c104 : checked scope107 (row107 104) = true := by decide +kernel
private theorem c105 : checked scope107 (row107 105) = true := by decide +kernel
private theorem c106 : checked scope107 (row107 106) = true := by decide +kernel
private theorem c108 : checked scope107 (row107 108) = true := by decide +kernel
private theorem c109 : checked scope107 (row107 109) = true := by decide +kernel
private theorem c112 : checked scope107 (row107 112) = true := by decide +kernel
private theorem c115 : checked scope107 (row107 115) = true := by decide +kernel

theorem rows107 : Rows 107 (drivers scope107) := by
  constructor
  · decide +kernel
  · intro d hd
    have lim : d ∈ Finset.Icc 2 115 := (Finset.mem_sdiff.mp hd).1
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp lim
    have correct : checked scope107 (row107 d) = true := by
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
      · exact ((by decide +kernel : 107 ∉ drivers scope107) hd).elim
      · exact c108
      · exact c109
      · exact ((by decide +kernel : 110 ∉ drivers scope107) hd).elim
      · exact ((by decide +kernel : 111 ∉ drivers scope107) hd).elim
      · exact c112
      · exact ((by decide +kernel : 113 ∉ drivers scope107) hd).elim
      · exact ((by decide +kernel : 114 ∉ drivers scope107) hd).elim
      · exact c115
    have key : ∀ i : Fin 116, i.val ∈ drivers scope107 → (row107 i.val).d = i.val := by
      decide +kernel
    have id : (row107 d).d = d := key ⟨d, by omega⟩ hd
    obtain ⟨barrier, closed⟩ := checked_row scope107 (row107 d) correct
    rw [id] at barrier closed
    exact ⟨(row107 d).L, barrier, closed⟩

/-- Larger prime terms preceding 107 belong to this explicit list. -/
theorem larger_prime_before_107 {i j : ℕ} (hit : x j = 107) (prime : (x i).Prime)
    (large : 107 < x i) (earlier : i < j) : x i = 109 := by
  have mem := prime_predecessor_mem rows107 prime rfl hit earlier
  have lim : x i ∈ Finset.Icc 2 115 := (Finset.mem_sdiff.mp mem).1
  have hi := (Finset.mem_Icc.mp lim).2
  have bound : ∀ q : Fin 116, q.val ∈ drivers scope107 → q.val.Prime →
      107 < q.val → q.val = 109 := by decide +kernel
  exact bound ⟨x i, by omega⟩ mem prime large

#print axioms rows107
#print axioms larger_prime_before_107

end DigitMultiple.Certificate.Extended
