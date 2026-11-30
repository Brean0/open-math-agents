import GeneralRows

/-! Finite arithmetic certificate for the prime 127 in OEIS A380494.
The rows (driver, cutoff, intermediate driver, witness) are copied from
`bounds.tsv`. All finite decisions use the Lean kernel. -/

namespace DigitMultiple.Certificate.Extended

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

def scope127 : Scope := ⟨127, 134, [127, 131, 133]⟩

private def row127 : ℕ → TableRow
  | 2 => ⟨2, 162665025866522, 63, 189999999999999⟩
  | 3 => ⟨3, 99999999999999, 0, 99999999999999⟩
  | 4 => ⟨4, 299999999999988, 0, 299999999999988⟩
  | 5 => ⟨5, 409513030188875, 63, 189999999999999⟩
  | 6 => ⟨6, 199999999999998, 0, 199999999999998⟩
  | 7 => ⟨7, 189999999999999, 0, 189999999999999⟩
  | 8 => ⟨8, 399999999999888, 0, 399999999999888⟩
  | 9 => ⟨9, 99999999999999, 0, 99999999999999⟩
  | 10 => ⟨10, 810214675684370, 63, 189999999999999⟩
  | 11 => ⟨11, 99999999999999, 0, 99999999999999⟩
  | 12 => ⟨12, 299999999999988, 0, 299999999999988⟩
  | 13 => ⟨13, 199899999999999, 0, 199899999999999⟩
  | 14 => ⟨14, 299989999999998, 0, 299989999999998⟩
  | 15 => ⟨15, 499999999999995, 0, 499999999999995⟩
  | 16 => ⟨16, 399999999999888, 0, 399999999999888⟩
  | 17 => ⟨17, 199999999999899, 0, 199999999999899⟩
  | 18 => ⟨18, 199999999999998, 0, 199999999999998⟩
  | 19 => ⟨19, 199999999998999, 0, 199999999998999⟩
  | 20 => ⟨20, 1626650258665220, 63, 189999999999999⟩
  | 21 => ⟨21, 189999999999999, 0, 189999999999999⟩
  | 22 => ⟨22, 199999999999998, 0, 199999999999998⟩
  | 23 => ⟨23, 289998999999999, 0, 289998999999999⟩
  | 24 => ⟨24, 399999999999888, 0, 399999999999888⟩
  | 25 => ⟨25, 699999999999975, 0, 699999999999975⟩
  | 26 => ⟨26, 299998999999998, 0, 299998999999998⟩
  | 27 => ⟨27, 189999999999999, 0, 189999999999999⟩
  | 28 => ⟨28, 389999999999988, 0, 389999999999988⟩
  | 29 => ⟨29, 189999999999999, 0, 189999999999999⟩
  | 30 => ⟨30, 999999999999990, 0, 999999999999990⟩
  | 31 => ⟨31, 299899998999999, 0, 299899998999999⟩
  | 32 => ⟨32, 499999999989888, 0, 499999999989888⟩
  | 33 => ⟨33, 99999999999999, 0, 99999999999999⟩
  | 34 => ⟨34, 299999989999998, 0, 299999989999998⟩
  | 35 => ⟨35, 689998999999995, 0, 689998999999995⟩
  | 36 => ⟨36, 299999999999988, 0, 299999999999988⟩
  | 37 => ⟨37, 666999999999999, 0, 666999999999999⟩
  | 38 => ⟨38, 389999998999998, 0, 389999998999998⟩
  | 39 => ⟨39, 199899999999999, 0, 199899999999999⟩
  | 40 => ⟨40, 2999999999999880, 0, 2999999999999880⟩
  | 41 => ⟨41, 298899999999999, 0, 298899999999999⟩
  | 42 => ⟨42, 299989999999998, 0, 299989999999998⟩
  | 43 => ⟨43, 299899989999999, 0, 299899989999999⟩
  | 44 => ⟨44, 399999999999996, 0, 399999999999996⟩
  | 45 => ⟨45, 499999999999995, 0, 499999999999995⟩
  | 46 => ⟨46, 299999999998998, 0, 299999999998998⟩
  | 47 => ⟨47, 299899999989999, 0, 299899999989999⟩
  | 48 => ⟨48, 399999999999888, 0, 399999999999888⟩
  | 49 => ⟨49, 199999999999989, 0, 199999999999989⟩
  | 50 => ⟨50, 4095130301888750, 63, 189999999999999⟩
  | 51 => ⟨51, 199999999999899, 0, 199999999999899⟩
  | 52 => ⟨52, 479999999999988, 0, 479999999999988⟩
  | 53 => ⟨53, 289998999999999, 0, 289998999999999⟩
  | 54 => ⟨54, 298999999999998, 0, 298999999999998⟩
  | 55 => ⟨55, 499999999999995, 0, 499999999999995⟩
  | 56 => ⟨56, 489999999999888, 0, 489999999999888⟩
  | 57 => ⟨57, 199999999998999, 0, 199999999998999⟩
  | 58 => ⟨58, 299999999989998, 0, 299999999989998⟩
  | 59 => ⟨59, 299979999999999, 0, 299979999999999⟩
  | 60 => ⟨60, 1999999999999980, 0, 1999999999999980⟩
  | 61 => ⟨61, 299899999989999, 0, 299899999989999⟩
  | 62 => ⟨62, 299999989999998, 0, 299999989999998⟩
  | 63 => ⟨63, 189999999999999, 0, 189999999999999⟩
  | 64 => ⟨64, 499999999989888, 0, 499999999989888⟩
  | 65 => ⟨65, 589999999999995, 0, 589999999999995⟩
  | 66 => ⟨66, 199999999999998, 0, 199999999999998⟩
  | 67 => ⟨67, 299989999999989, 0, 299989999999989⟩
  | 68 => ⟨68, 399899999999988, 0, 399899999999988⟩
  | 69 => ⟨69, 289998999999999, 0, 289998999999999⟩
  | 70 => ⟨70, 1899999999999990, 0, 1899999999999990⟩
  | 71 => ⟨71, 289999998999999, 0, 289999998999999⟩
  | 72 => ⟨72, 399999999999888, 0, 399999999999888⟩
  | 73 => ⟨73, 289999899999999, 0, 289999899999999⟩
  | 74 => ⟨74, 667999999999998, 0, 667999999999998⟩
  | 75 => ⟨75, 699999999999975, 0, 699999999999975⟩
  | 76 => ⟨76, 399899999999988, 0, 399899999999988⟩
  | 77 => ⟨77, 298989999999999, 0, 298989999999999⟩
  | 78 => ⟨78, 299998999999998, 0, 299998999999998⟩
  | 79 => ⟨79, 298999999999899, 0, 298999999999899⟩
  | 80 => ⟨80, 3999999999998880, 0, 3999999999998880⟩
  | 81 => ⟨81, 199989999999999, 0, 199989999999999⟩
  | 82 => ⟨82, 597799999999998, 0, 597799999999998⟩
  | 83 => ⟨83, 298999999999899, 0, 298999999999899⟩
  | 84 => ⟨84, 389999999999988, 0, 389999999999988⟩
  | 85 => ⟨85, 599999998999995, 0, 599999998999995⟩
  | 86 => ⟨86, 398999998999998, 0, 398999998999998⟩
  | 87 => ⟨87, 189999999999999, 0, 189999999999999⟩
  | 88 => ⟨88, 499999999999896, 0, 499999999999896⟩
  | 89 => ⟨89, 289999999999899, 0, 289999999999899⟩
  | 90 => ⟨90, 999999999999990, 0, 999999999999990⟩
  | 91 => ⟨91, 598869999999999, 0, 598869999999999⟩
  | 92 => ⟨92, 398999999999988, 0, 398999999999988⟩
  | 93 => ⟨93, 299899998999999, 0, 299899998999999⟩
  | 94 => ⟨94, 299999999999988, 0, 299999999999988⟩
  | 95 => ⟨95, 599999989999995, 0, 599999989999995⟩
  | 96 => ⟨96, 499999999989888, 0, 499999999989888⟩
  | 97 => ⟨97, 299998998999999, 0, 299998998999999⟩
  | 98 => ⟨98, 399999899989998, 0, 399999899989998⟩
  | 99 => ⟨99, 99999999999999, 0, 99999999999999⟩
  | 100 => ⟨100, 8102146756843700, 63, 189999999999999⟩
  | 101 => ⟨101, 909999999999999, 0, 909999999999999⟩
  | 102 => ⟨102, 299999989999998, 0, 299999989999998⟩
  | 103 => ⟨103, 389899999899999, 0, 389899999899999⟩
  | 104 => ⟨104, 499999999999968, 0, 499999999999968⟩
  | 105 => ⟨105, 689998999999995, 0, 689998999999995⟩
  | 106 => ⟨106, 299998999999998, 0, 299998999999998⟩
  | 107 => ⟨107, 388999999899999, 0, 388999999899999⟩
  | 108 => ⟨108, 389999999999988, 0, 389999999999988⟩
  | 109 => ⟨109, 199999999999989, 0, 199999999999989⟩
  | 110 => ⟨110, 999999999999990, 0, 999999999999990⟩
  | 111 => ⟨111, 666999999999999, 0, 666999999999999⟩
  | 112 => ⟨112, 489999999999888, 0, 489999999999888⟩
  | 113 => ⟨113, 389989999999989, 0, 389989999999989⟩
  | 114 => ⟨114, 389999998999998, 0, 389999998999998⟩
  | 115 => ⟨115, 689999999989995, 0, 689999999989995⟩
  | 116 => ⟨116, 399999999999888, 0, 399999999999888⟩
  | 117 => ⟨117, 199899999999999, 0, 199899999999999⟩
  | 118 => ⟨118, 399989999999898, 0, 399989999999898⟩
  | 119 => ⟨119, 379999998999999, 0, 379999998999999⟩
  | 120 => ⟨120, 2999999999999880, 0, 2999999999999880⟩
  | 121 => ⟨121, 199999998999999, 0, 199999998999999⟩
  | 122 => ⟨122, 398999999899998, 0, 398999999899998⟩
  | 123 => ⟨123, 298899999999999, 0, 298899999999999⟩
  | 124 => ⟨124, 399999999999888, 0, 399999999999888⟩
  | 125 => ⟨125, 799999999999875, 0, 799999999999875⟩
  | 126 => ⟨126, 299989999999998, 0, 299989999999998⟩
  | 128 => ⟨128, 499999999989888, 0, 499999999989888⟩
  | 129 => ⟨129, 299899989999999, 0, 299899989999999⟩
  | 130 => ⟨130, 1998999999999990, 0, 1998999999999990⟩
  | 132 => ⟨132, 399999999999996, 0, 399999999999996⟩
  | 134 => ⟨134, 488999999899998, 0, 488999999899998⟩
  | _ => ⟨0, 0, 0, 0⟩

private theorem c2 : checked scope127 (row127 2) = true := by decide +kernel
private theorem c3 : checked scope127 (row127 3) = true := by decide +kernel
private theorem c4 : checked scope127 (row127 4) = true := by decide +kernel
private theorem c5 : checked scope127 (row127 5) = true := by decide +kernel
private theorem c6 : checked scope127 (row127 6) = true := by decide +kernel
private theorem c7 : checked scope127 (row127 7) = true := by decide +kernel
private theorem c8 : checked scope127 (row127 8) = true := by decide +kernel
private theorem c9 : checked scope127 (row127 9) = true := by decide +kernel
private theorem c10 : checked scope127 (row127 10) = true := by decide +kernel
private theorem c11 : checked scope127 (row127 11) = true := by decide +kernel
private theorem c12 : checked scope127 (row127 12) = true := by decide +kernel
private theorem c13 : checked scope127 (row127 13) = true := by decide +kernel
private theorem c14 : checked scope127 (row127 14) = true := by decide +kernel
private theorem c15 : checked scope127 (row127 15) = true := by decide +kernel
private theorem c16 : checked scope127 (row127 16) = true := by decide +kernel
private theorem c17 : checked scope127 (row127 17) = true := by decide +kernel
private theorem c18 : checked scope127 (row127 18) = true := by decide +kernel
private theorem c19 : checked scope127 (row127 19) = true := by decide +kernel
private theorem c20 : checked scope127 (row127 20) = true := by decide +kernel
private theorem c21 : checked scope127 (row127 21) = true := by decide +kernel
private theorem c22 : checked scope127 (row127 22) = true := by decide +kernel
private theorem c23 : checked scope127 (row127 23) = true := by decide +kernel
private theorem c24 : checked scope127 (row127 24) = true := by decide +kernel
private theorem c25 : checked scope127 (row127 25) = true := by decide +kernel
private theorem c26 : checked scope127 (row127 26) = true := by decide +kernel
private theorem c27 : checked scope127 (row127 27) = true := by decide +kernel
private theorem c28 : checked scope127 (row127 28) = true := by decide +kernel
private theorem c29 : checked scope127 (row127 29) = true := by decide +kernel
private theorem c30 : checked scope127 (row127 30) = true := by decide +kernel
private theorem c31 : checked scope127 (row127 31) = true := by decide +kernel
private theorem c32 : checked scope127 (row127 32) = true := by decide +kernel
private theorem c33 : checked scope127 (row127 33) = true := by decide +kernel
private theorem c34 : checked scope127 (row127 34) = true := by decide +kernel
private theorem c35 : checked scope127 (row127 35) = true := by decide +kernel
private theorem c36 : checked scope127 (row127 36) = true := by decide +kernel
private theorem c37 : checked scope127 (row127 37) = true := by decide +kernel
private theorem c38 : checked scope127 (row127 38) = true := by decide +kernel
private theorem c39 : checked scope127 (row127 39) = true := by decide +kernel
private theorem c40 : checked scope127 (row127 40) = true := by decide +kernel
private theorem c41 : checked scope127 (row127 41) = true := by decide +kernel
private theorem c42 : checked scope127 (row127 42) = true := by decide +kernel
private theorem c43 : checked scope127 (row127 43) = true := by decide +kernel
private theorem c44 : checked scope127 (row127 44) = true := by decide +kernel
private theorem c45 : checked scope127 (row127 45) = true := by decide +kernel
private theorem c46 : checked scope127 (row127 46) = true := by decide +kernel
private theorem c47 : checked scope127 (row127 47) = true := by decide +kernel
private theorem c48 : checked scope127 (row127 48) = true := by decide +kernel
private theorem c49 : checked scope127 (row127 49) = true := by decide +kernel
private theorem c50 : checked scope127 (row127 50) = true := by decide +kernel
private theorem c51 : checked scope127 (row127 51) = true := by decide +kernel
private theorem c52 : checked scope127 (row127 52) = true := by decide +kernel
private theorem c53 : checked scope127 (row127 53) = true := by decide +kernel
private theorem c54 : checked scope127 (row127 54) = true := by decide +kernel
private theorem c55 : checked scope127 (row127 55) = true := by decide +kernel
private theorem c56 : checked scope127 (row127 56) = true := by decide +kernel
private theorem c57 : checked scope127 (row127 57) = true := by decide +kernel
private theorem c58 : checked scope127 (row127 58) = true := by decide +kernel
private theorem c59 : checked scope127 (row127 59) = true := by decide +kernel
private theorem c60 : checked scope127 (row127 60) = true := by decide +kernel
private theorem c61 : checked scope127 (row127 61) = true := by decide +kernel
private theorem c62 : checked scope127 (row127 62) = true := by decide +kernel
private theorem c63 : checked scope127 (row127 63) = true := by decide +kernel
private theorem c64 : checked scope127 (row127 64) = true := by decide +kernel
private theorem c65 : checked scope127 (row127 65) = true := by decide +kernel
private theorem c66 : checked scope127 (row127 66) = true := by decide +kernel
private theorem c67 : checked scope127 (row127 67) = true := by decide +kernel
private theorem c68 : checked scope127 (row127 68) = true := by decide +kernel
private theorem c69 : checked scope127 (row127 69) = true := by decide +kernel
private theorem c70 : checked scope127 (row127 70) = true := by decide +kernel
private theorem c71 : checked scope127 (row127 71) = true := by decide +kernel
private theorem c72 : checked scope127 (row127 72) = true := by decide +kernel
private theorem c73 : checked scope127 (row127 73) = true := by decide +kernel
private theorem c74 : checked scope127 (row127 74) = true := by decide +kernel
private theorem c75 : checked scope127 (row127 75) = true := by decide +kernel
private theorem c76 : checked scope127 (row127 76) = true := by decide +kernel
private theorem c77 : checked scope127 (row127 77) = true := by decide +kernel
private theorem c78 : checked scope127 (row127 78) = true := by decide +kernel
private theorem c79 : checked scope127 (row127 79) = true := by decide +kernel
private theorem c80 : checked scope127 (row127 80) = true := by decide +kernel
private theorem c81 : checked scope127 (row127 81) = true := by decide +kernel
private theorem c82 : checked scope127 (row127 82) = true := by decide +kernel
private theorem c83 : checked scope127 (row127 83) = true := by decide +kernel
private theorem c84 : checked scope127 (row127 84) = true := by decide +kernel
private theorem c85 : checked scope127 (row127 85) = true := by decide +kernel
private theorem c86 : checked scope127 (row127 86) = true := by decide +kernel
private theorem c87 : checked scope127 (row127 87) = true := by decide +kernel
private theorem c88 : checked scope127 (row127 88) = true := by decide +kernel
private theorem c89 : checked scope127 (row127 89) = true := by decide +kernel
private theorem c90 : checked scope127 (row127 90) = true := by decide +kernel
private theorem c91 : checked scope127 (row127 91) = true := by decide +kernel
private theorem c92 : checked scope127 (row127 92) = true := by decide +kernel
private theorem c93 : checked scope127 (row127 93) = true := by decide +kernel
private theorem c94 : checked scope127 (row127 94) = true := by decide +kernel
private theorem c95 : checked scope127 (row127 95) = true := by decide +kernel
private theorem c96 : checked scope127 (row127 96) = true := by decide +kernel
private theorem c97 : checked scope127 (row127 97) = true := by decide +kernel
private theorem c98 : checked scope127 (row127 98) = true := by decide +kernel
private theorem c99 : checked scope127 (row127 99) = true := by decide +kernel
private theorem c100 : checked scope127 (row127 100) = true := by decide +kernel
private theorem c101 : checked scope127 (row127 101) = true := by decide +kernel
private theorem c102 : checked scope127 (row127 102) = true := by decide +kernel
private theorem c103 : checked scope127 (row127 103) = true := by decide +kernel
private theorem c104 : checked scope127 (row127 104) = true := by decide +kernel
private theorem c105 : checked scope127 (row127 105) = true := by decide +kernel
private theorem c106 : checked scope127 (row127 106) = true := by decide +kernel
private theorem c107 : checked scope127 (row127 107) = true := by decide +kernel
private theorem c108 : checked scope127 (row127 108) = true := by decide +kernel
private theorem c109 : checked scope127 (row127 109) = true := by decide +kernel
private theorem c110 : checked scope127 (row127 110) = true := by decide +kernel
private theorem c111 : checked scope127 (row127 111) = true := by decide +kernel
private theorem c112 : checked scope127 (row127 112) = true := by decide +kernel
private theorem c113 : checked scope127 (row127 113) = true := by decide +kernel
private theorem c114 : checked scope127 (row127 114) = true := by decide +kernel
private theorem c115 : checked scope127 (row127 115) = true := by decide +kernel
private theorem c116 : checked scope127 (row127 116) = true := by decide +kernel
private theorem c117 : checked scope127 (row127 117) = true := by decide +kernel
private theorem c118 : checked scope127 (row127 118) = true := by decide +kernel
private theorem c119 : checked scope127 (row127 119) = true := by decide +kernel
private theorem c120 : checked scope127 (row127 120) = true := by decide +kernel
private theorem c121 : checked scope127 (row127 121) = true := by decide +kernel
private theorem c122 : checked scope127 (row127 122) = true := by decide +kernel
private theorem c123 : checked scope127 (row127 123) = true := by decide +kernel
private theorem c124 : checked scope127 (row127 124) = true := by decide +kernel
private theorem c125 : checked scope127 (row127 125) = true := by decide +kernel
private theorem c126 : checked scope127 (row127 126) = true := by decide +kernel
private theorem c128 : checked scope127 (row127 128) = true := by decide +kernel
private theorem c129 : checked scope127 (row127 129) = true := by decide +kernel
private theorem c130 : checked scope127 (row127 130) = true := by decide +kernel
private theorem c132 : checked scope127 (row127 132) = true := by decide +kernel
private theorem c134 : checked scope127 (row127 134) = true := by decide +kernel

theorem rows127 : Rows 127 (drivers scope127) := by
  constructor
  · decide +kernel
  · intro d hd
    have lim : d ∈ Finset.Icc 2 134 := (Finset.mem_sdiff.mp hd).1
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp lim
    have correct : checked scope127 (row127 d) = true := by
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
      · exact c113
      · exact c114
      · exact c115
      · exact c116
      · exact c117
      · exact c118
      · exact c119
      · exact c120
      · exact c121
      · exact c122
      · exact c123
      · exact c124
      · exact c125
      · exact c126
      · exact ((by decide +kernel : 127 ∉ drivers scope127) hd).elim
      · exact c128
      · exact c129
      · exact c130
      · exact ((by decide +kernel : 131 ∉ drivers scope127) hd).elim
      · exact c132
      · exact ((by decide +kernel : 133 ∉ drivers scope127) hd).elim
      · exact c134
    have key : ∀ i : Fin 135, i.val ∈ drivers scope127 → (row127 i.val).d = i.val := by
      decide +kernel
    have id : (row127 d).d = d := key ⟨d, by omega⟩ hd
    obtain ⟨barrier, closed⟩ := checked_row scope127 (row127 d) correct
    rw [id] at barrier closed
    exact ⟨(row127 d).L, barrier, closed⟩

/-- The prime 127 precedes every larger prime in the canonical sequence. -/
theorem prime_127_before_every_larger_prime {i j : ℕ} (hit : x i = 127)
    (prime : (x j).Prime) (large : 127 < x j) : i < j := by
  apply before_all_larger rows127 _ hit prime large
  intro q hq hp
  have lim : q ∈ Finset.Icc 2 134 := (Finset.mem_sdiff.mp hq).1
  have hi := (Finset.mem_Icc.mp lim).2
  have bound : ∀ q : Fin 135, q.val ∈ drivers scope127 → q.val.Prime →
      q.val ≤ 127 := by decide +kernel
  exact bound ⟨q, by omega⟩ hq hp

#print axioms rows127
#print axioms prime_127_before_every_larger_prime

end DigitMultiple.Certificate.Extended
