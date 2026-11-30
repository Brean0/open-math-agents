import GeneralRows

/-! Finite arithmetic certificate for the prime 109 in OEIS A380494.
The rows (driver, cutoff, intermediate driver, witness) are copied from
`bounds.tsv`. All finite decisions use the Lean kernel. -/

namespace DigitMultiple.Certificate.Extended

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

def scope109 : Scope := ⟨109, 110, [109]⟩

private def row109 : ℕ → TableRow
  | 2 => ⟨2, 1191693218858, 63, 999999999999⟩
  | 3 => ⟨3, 999999999999, 0, 999999999999⟩
  | 4 => ⟨4, 2256006983984, 63, 999999999999⟩
  | 5 => ⟨5, 2975753522645, 63, 999999999999⟩
  | 6 => ⟨6, 1999999999998, 0, 1999999999998⟩
  | 7 => ⟨7, 999999999999, 0, 999999999999⟩
  | 8 => ⟨8, 3999999999888, 0, 3999999999888⟩
  | 9 => ⟨9, 999999999999, 0, 999999999999⟩
  | 10 => ⟨10, 6469509128570, 63, 999999999999⟩
  | 11 => ⟨11, 999999999999, 0, 999999999999⟩
  | 12 => ⟨12, 2999999999988, 0, 2999999999988⟩
  | 13 => ⟨13, 999999999999, 0, 999999999999⟩
  | 14 => ⟨14, 1999999999998, 0, 1999999999998⟩
  | 15 => ⟨15, 4999999999995, 0, 4999999999995⟩
  | 16 => ⟨16, 3999999999888, 0, 3999999999888⟩
  | 17 => ⟨17, 2899999999998, 0, 2899999999998⟩
  | 18 => ⟨18, 1999999999998, 0, 1999999999998⟩
  | 19 => ⟨19, 2899999989999, 0, 2899999989999⟩
  | 20 => ⟨20, 11916932188580, 63, 999999999999⟩
  | 21 => ⟨21, 999999999999, 0, 999999999999⟩
  | 22 => ⟨22, 1999999999998, 0, 1999999999998⟩
  | 23 => ⟨23, 1999899999999, 0, 1999899999999⟩
  | 24 => ⟨24, 3999999999888, 0, 3999999999888⟩
  | 25 => ⟨25, 6999999999975, 0, 6999999999975⟩
  | 26 => ⟨26, 1999999999998, 0, 1999999999998⟩
  | 27 => ⟨27, 999999999999, 0, 999999999999⟩
  | 28 => ⟨28, 3998999999988, 0, 3998999999988⟩
  | 29 => ⟨29, 1999999999989, 0, 1999999999989⟩
  | 30 => ⟨30, 9999999999990, 0, 9999999999990⟩
  | 31 => ⟨31, 1999999999899, 0, 1999999999899⟩
  | 32 => ⟨32, 4999999989888, 0, 4999999989888⟩
  | 33 => ⟨33, 999999999999, 0, 999999999999⟩
  | 34 => ⟨34, 2899999999998, 0, 2899999999998⟩
  | 35 => ⟨35, 4999999999995, 0, 4999999999995⟩
  | 36 => ⟨36, 2999999999988, 0, 2999999999988⟩
  | 37 => ⟨37, 999999999999, 0, 999999999999⟩
  | 38 => ⟨38, 3899999998998, 0, 3899999998998⟩
  | 39 => ⟨39, 999999999999, 0, 999999999999⟩
  | 40 => ⟨40, 22560069839840, 63, 999999999999⟩
  | 41 => ⟨41, 2998899999999, 0, 2998899999999⟩
  | 42 => ⟨42, 1999999999998, 0, 1999999999998⟩
  | 43 => ⟨43, 1998999999999, 0, 1998999999999⟩
  | 44 => ⟨44, 3999999999996, 0, 3999999999996⟩
  | 45 => ⟨45, 4999999999995, 0, 4999999999995⟩
  | 46 => ⟨46, 2999989999998, 0, 2999989999998⟩
  | 47 => ⟨47, 2989899999999, 0, 2989899999999⟩
  | 48 => ⟨48, 3999999999888, 0, 3999999999888⟩
  | 49 => ⟨49, 2998989999999, 0, 2998989999999⟩
  | 50 => ⟨50, 29757535226450, 63, 999999999999⟩
  | 51 => ⟨51, 2899999999998, 0, 2899999999998⟩
  | 52 => ⟨52, 3999999999996, 0, 3999999999996⟩
  | 53 => ⟨53, 2999999998998, 0, 2999999998998⟩
  | 54 => ⟨54, 1999999999998, 0, 1999999999998⟩
  | 55 => ⟨55, 4999999999995, 0, 4999999999995⟩
  | 56 => ⟨56, 4899999999888, 0, 4899999999888⟩
  | 57 => ⟨57, 2899999989999, 0, 2899999989999⟩
  | 58 => ⟨58, 3898999999998, 0, 3898999999998⟩
  | 59 => ⟨59, 2999998998999, 0, 2999998998999⟩
  | 60 => ⟨60, 19999999999980, 0, 19999999999980⟩
  | 61 => ⟨61, 2999998998999, 0, 2999998998999⟩
  | 62 => ⟨62, 2999999999988, 0, 2999999999988⟩
  | 63 => ⟨63, 999999999999, 0, 999999999999⟩
  | 64 => ⟨64, 4999999989888, 0, 4999999989888⟩
  | 65 => ⟨65, 4999999999995, 0, 4999999999995⟩
  | 66 => ⟨66, 1999999999998, 0, 1999999999998⟩
  | 67 => ⟨67, 2899999899999, 0, 2899999899999⟩
  | 68 => ⟨68, 3999999899988, 0, 3999999899988⟩
  | 69 => ⟨69, 1999899999999, 0, 1999899999999⟩
  | 70 => ⟨70, 9999999999990, 0, 9999999999990⟩
  | 71 => ⟨71, 2998899999999, 0, 2998899999999⟩
  | 72 => ⟨72, 3999999999888, 0, 3999999999888⟩
  | 73 => ⟨73, 3889999899999, 0, 3889999899999⟩
  | 74 => ⟨74, 1999999999998, 0, 1999999999998⟩
  | 75 => ⟨75, 6999999999975, 0, 6999999999975⟩
  | 76 => ⟨76, 4889999999988, 0, 4889999999988⟩
  | 77 => ⟨77, 999999999999, 0, 999999999999⟩
  | 78 => ⟨78, 1999999999998, 0, 1999999999998⟩
  | 79 => ⟨79, 2889999999999, 0, 2889999999999⟩
  | 80 => ⟨80, 39999999998880, 0, 39999999998880⟩
  | 81 => ⟨81, 1999998999999, 0, 1999998999999⟩
  | 82 => ⟨82, 5997799999998, 0, 5997799999998⟩
  | 83 => ⟨83, 2999998998999, 0, 2999998998999⟩
  | 84 => ⟨84, 3998999999988, 0, 3998999999988⟩
  | 85 => ⟨85, 5999989999995, 0, 5999989999995⟩
  | 86 => ⟨86, 3899999989998, 0, 3899999989998⟩
  | 87 => ⟨87, 1999999999989, 0, 1999999999989⟩
  | 88 => ⟨88, 4999999999896, 0, 4999999999896⟩
  | 89 => ⟨89, 3989989899999, 0, 3989989899999⟩
  | 90 => ⟨90, 9999999999990, 0, 9999999999990⟩
  | 91 => ⟨91, 999999999999, 0, 999999999999⟩
  | 92 => ⟨92, 4899999999888, 0, 4899999999888⟩
  | 93 => ⟨93, 1999999999899, 0, 1999999999899⟩
  | 94 => ⟨94, 3899999999988, 0, 3899999999988⟩
  | 95 => ⟨95, 5998999999995, 0, 5998999999995⟩
  | 96 => ⟨96, 4999999989888, 0, 4999999989888⟩
  | 97 => ⟨97, 2989999999899, 0, 2989999999899⟩
  | 98 => ⟨98, 3889999999998, 0, 3889999999998⟩
  | 99 => ⟨99, 999999999999, 0, 999999999999⟩
  | 100 => ⟨100, 64695091285700, 63, 999999999999⟩
  | 101 => ⟨101, 999999999999, 0, 999999999999⟩
  | 102 => ⟨102, 2899999999998, 0, 2899999999998⟩
  | 103 => ⟨103, 3989899899999, 0, 3989899899999⟩
  | 104 => ⟨104, 4999989999888, 0, 4999989999888⟩
  | 105 => ⟨105, 4999999999995, 0, 4999999999995⟩
  | 106 => ⟨106, 2999999998998, 0, 2999999998998⟩
  | 107 => ⟨107, 3799999899999, 0, 3799999899999⟩
  | 108 => ⟨108, 3899999999988, 0, 3899999999988⟩
  | 110 => ⟨110, 9999999999990, 0, 9999999999990⟩
  | _ => ⟨0, 0, 0, 0⟩

private theorem c2 : checked scope109 (row109 2) = true := by decide +kernel
private theorem c3 : checked scope109 (row109 3) = true := by decide +kernel
private theorem c4 : checked scope109 (row109 4) = true := by decide +kernel
private theorem c5 : checked scope109 (row109 5) = true := by decide +kernel
private theorem c6 : checked scope109 (row109 6) = true := by decide +kernel
private theorem c7 : checked scope109 (row109 7) = true := by decide +kernel
private theorem c8 : checked scope109 (row109 8) = true := by decide +kernel
private theorem c9 : checked scope109 (row109 9) = true := by decide +kernel
private theorem c10 : checked scope109 (row109 10) = true := by decide +kernel
private theorem c11 : checked scope109 (row109 11) = true := by decide +kernel
private theorem c12 : checked scope109 (row109 12) = true := by decide +kernel
private theorem c13 : checked scope109 (row109 13) = true := by decide +kernel
private theorem c14 : checked scope109 (row109 14) = true := by decide +kernel
private theorem c15 : checked scope109 (row109 15) = true := by decide +kernel
private theorem c16 : checked scope109 (row109 16) = true := by decide +kernel
private theorem c17 : checked scope109 (row109 17) = true := by decide +kernel
private theorem c18 : checked scope109 (row109 18) = true := by decide +kernel
private theorem c19 : checked scope109 (row109 19) = true := by decide +kernel
private theorem c20 : checked scope109 (row109 20) = true := by decide +kernel
private theorem c21 : checked scope109 (row109 21) = true := by decide +kernel
private theorem c22 : checked scope109 (row109 22) = true := by decide +kernel
private theorem c23 : checked scope109 (row109 23) = true := by decide +kernel
private theorem c24 : checked scope109 (row109 24) = true := by decide +kernel
private theorem c25 : checked scope109 (row109 25) = true := by decide +kernel
private theorem c26 : checked scope109 (row109 26) = true := by decide +kernel
private theorem c27 : checked scope109 (row109 27) = true := by decide +kernel
private theorem c28 : checked scope109 (row109 28) = true := by decide +kernel
private theorem c29 : checked scope109 (row109 29) = true := by decide +kernel
private theorem c30 : checked scope109 (row109 30) = true := by decide +kernel
private theorem c31 : checked scope109 (row109 31) = true := by decide +kernel
private theorem c32 : checked scope109 (row109 32) = true := by decide +kernel
private theorem c33 : checked scope109 (row109 33) = true := by decide +kernel
private theorem c34 : checked scope109 (row109 34) = true := by decide +kernel
private theorem c35 : checked scope109 (row109 35) = true := by decide +kernel
private theorem c36 : checked scope109 (row109 36) = true := by decide +kernel
private theorem c37 : checked scope109 (row109 37) = true := by decide +kernel
private theorem c38 : checked scope109 (row109 38) = true := by decide +kernel
private theorem c39 : checked scope109 (row109 39) = true := by decide +kernel
private theorem c40 : checked scope109 (row109 40) = true := by decide +kernel
private theorem c41 : checked scope109 (row109 41) = true := by decide +kernel
private theorem c42 : checked scope109 (row109 42) = true := by decide +kernel
private theorem c43 : checked scope109 (row109 43) = true := by decide +kernel
private theorem c44 : checked scope109 (row109 44) = true := by decide +kernel
private theorem c45 : checked scope109 (row109 45) = true := by decide +kernel
private theorem c46 : checked scope109 (row109 46) = true := by decide +kernel
private theorem c47 : checked scope109 (row109 47) = true := by decide +kernel
private theorem c48 : checked scope109 (row109 48) = true := by decide +kernel
private theorem c49 : checked scope109 (row109 49) = true := by decide +kernel
private theorem c50 : checked scope109 (row109 50) = true := by decide +kernel
private theorem c51 : checked scope109 (row109 51) = true := by decide +kernel
private theorem c52 : checked scope109 (row109 52) = true := by decide +kernel
private theorem c53 : checked scope109 (row109 53) = true := by decide +kernel
private theorem c54 : checked scope109 (row109 54) = true := by decide +kernel
private theorem c55 : checked scope109 (row109 55) = true := by decide +kernel
private theorem c56 : checked scope109 (row109 56) = true := by decide +kernel
private theorem c57 : checked scope109 (row109 57) = true := by decide +kernel
private theorem c58 : checked scope109 (row109 58) = true := by decide +kernel
private theorem c59 : checked scope109 (row109 59) = true := by decide +kernel
private theorem c60 : checked scope109 (row109 60) = true := by decide +kernel
private theorem c61 : checked scope109 (row109 61) = true := by decide +kernel
private theorem c62 : checked scope109 (row109 62) = true := by decide +kernel
private theorem c63 : checked scope109 (row109 63) = true := by decide +kernel
private theorem c64 : checked scope109 (row109 64) = true := by decide +kernel
private theorem c65 : checked scope109 (row109 65) = true := by decide +kernel
private theorem c66 : checked scope109 (row109 66) = true := by decide +kernel
private theorem c67 : checked scope109 (row109 67) = true := by decide +kernel
private theorem c68 : checked scope109 (row109 68) = true := by decide +kernel
private theorem c69 : checked scope109 (row109 69) = true := by decide +kernel
private theorem c70 : checked scope109 (row109 70) = true := by decide +kernel
private theorem c71 : checked scope109 (row109 71) = true := by decide +kernel
private theorem c72 : checked scope109 (row109 72) = true := by decide +kernel
private theorem c73 : checked scope109 (row109 73) = true := by decide +kernel
private theorem c74 : checked scope109 (row109 74) = true := by decide +kernel
private theorem c75 : checked scope109 (row109 75) = true := by decide +kernel
private theorem c76 : checked scope109 (row109 76) = true := by decide +kernel
private theorem c77 : checked scope109 (row109 77) = true := by decide +kernel
private theorem c78 : checked scope109 (row109 78) = true := by decide +kernel
private theorem c79 : checked scope109 (row109 79) = true := by decide +kernel
private theorem c80 : checked scope109 (row109 80) = true := by decide +kernel
private theorem c81 : checked scope109 (row109 81) = true := by decide +kernel
private theorem c82 : checked scope109 (row109 82) = true := by decide +kernel
private theorem c83 : checked scope109 (row109 83) = true := by decide +kernel
private theorem c84 : checked scope109 (row109 84) = true := by decide +kernel
private theorem c85 : checked scope109 (row109 85) = true := by decide +kernel
private theorem c86 : checked scope109 (row109 86) = true := by decide +kernel
private theorem c87 : checked scope109 (row109 87) = true := by decide +kernel
private theorem c88 : checked scope109 (row109 88) = true := by decide +kernel
private theorem c89 : checked scope109 (row109 89) = true := by decide +kernel
private theorem c90 : checked scope109 (row109 90) = true := by decide +kernel
private theorem c91 : checked scope109 (row109 91) = true := by decide +kernel
private theorem c92 : checked scope109 (row109 92) = true := by decide +kernel
private theorem c93 : checked scope109 (row109 93) = true := by decide +kernel
private theorem c94 : checked scope109 (row109 94) = true := by decide +kernel
private theorem c95 : checked scope109 (row109 95) = true := by decide +kernel
private theorem c96 : checked scope109 (row109 96) = true := by decide +kernel
private theorem c97 : checked scope109 (row109 97) = true := by decide +kernel
private theorem c98 : checked scope109 (row109 98) = true := by decide +kernel
private theorem c99 : checked scope109 (row109 99) = true := by decide +kernel
private theorem c100 : checked scope109 (row109 100) = true := by decide +kernel
private theorem c101 : checked scope109 (row109 101) = true := by decide +kernel
private theorem c102 : checked scope109 (row109 102) = true := by decide +kernel
private theorem c103 : checked scope109 (row109 103) = true := by decide +kernel
private theorem c104 : checked scope109 (row109 104) = true := by decide +kernel
private theorem c105 : checked scope109 (row109 105) = true := by decide +kernel
private theorem c106 : checked scope109 (row109 106) = true := by decide +kernel
private theorem c107 : checked scope109 (row109 107) = true := by decide +kernel
private theorem c108 : checked scope109 (row109 108) = true := by decide +kernel
private theorem c110 : checked scope109 (row109 110) = true := by decide +kernel

theorem rows109 : Rows 109 (drivers scope109) := by
  constructor
  · decide +kernel
  · intro d hd
    have lim : d ∈ Finset.Icc 2 110 := (Finset.mem_sdiff.mp hd).1
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp lim
    have correct : checked scope109 (row109 d) = true := by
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
      · exact ((by decide +kernel : 109 ∉ drivers scope109) hd).elim
      · exact c110
    have key : ∀ i : Fin 111, i.val ∈ drivers scope109 → (row109 i.val).d = i.val := by
      decide +kernel
    have id : (row109 d).d = d := key ⟨d, by omega⟩ hd
    obtain ⟨barrier, closed⟩ := checked_row scope109 (row109 d) correct
    rw [id] at barrier closed
    exact ⟨(row109 d).L, barrier, closed⟩

/-- The prime 109 precedes every larger prime in the canonical sequence. -/
theorem prime_109_before_every_larger_prime {i j : ℕ} (hit : x i = 109)
    (prime : (x j).Prime) (large : 109 < x j) : i < j := by
  apply before_all_larger rows109 _ hit prime large
  intro q hq hp
  have lim : q ∈ Finset.Icc 2 110 := (Finset.mem_sdiff.mp hq).1
  have hi := (Finset.mem_Icc.mp lim).2
  have bound : ∀ q : Fin 111, q.val ∈ drivers scope109 → q.val.Prime →
      q.val ≤ 109 := by decide +kernel
  exact bound ⟨q, by omega⟩ hq hp

#print axioms rows109
#print axioms prime_109_before_every_larger_prime

end DigitMultiple.Certificate.Extended
