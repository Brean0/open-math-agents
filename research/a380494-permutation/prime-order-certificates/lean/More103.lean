import GeneralRows

/-! Finite arithmetic certificate for the prime 103 in OEIS A380494.
The rows (driver, cutoff, intermediate driver, witness) are copied from
`bounds.tsv`. All finite decisions use the Lean kernel. -/

namespace DigitMultiple.Certificate.Extended

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

def scope103 : Scope := ⟨103, 109, [103, 105, 106, 107, 108]⟩

private def row103 : ℕ → TableRow
  | 2 => ⟨2, 476516334182, 51, 499999998999⟩
  | 3 => ⟨3, 249983042142, 49, 499989999999⟩
  | 4 => ⟨4, 599999999988, 0, 599999999988⟩
  | 5 => ⟨5, 799999999995, 0, 799999999995⟩
  | 6 => ⟨6, 499999999998, 0, 499999999998⟩
  | 7 => ⟨7, 499989999999, 0, 499989999999⟩
  | 8 => ⟨8, 699999999888, 0, 699999999888⟩
  | 9 => ⟨9, 443523198105, 46, 699998999898⟩
  | 10 => ⟨10, 2366548314350, 51, 499999998999⟩
  | 11 => ⟨11, 669999999999, 0, 669999999999⟩
  | 12 => ⟨12, 599999999988, 0, 599999999988⟩
  | 13 => ⟨13, 599898999999, 0, 599898999999⟩
  | 14 => ⟨14, 689998999998, 0, 689998999998⟩
  | 15 => ⟨15, 799999999995, 0, 799999999995⟩
  | 16 => ⟨16, 699999999888, 0, 699999999888⟩
  | 17 => ⟨17, 499999998999, 0, 499999998999⟩
  | 18 => ⟨18, 986352549444, 64, 799999989888⟩
  | 19 => ⟨19, 499999998999, 0, 499999998999⟩
  | 20 => ⟨20, 4765163341820, 51, 499999998999⟩
  | 21 => ⟨21, 499989999999, 0, 499989999999⟩
  | 22 => ⟨22, 679999999998, 0, 679999999998⟩
  | 23 => ⟨23, 598999899999, 0, 598999899999⟩
  | 24 => ⟨24, 699999999888, 0, 699999999888⟩
  | 25 => ⟨25, 999999999975, 0, 999999999975⟩
  | 26 => ⟨26, 599899999998, 0, 599899999998⟩
  | 27 => ⟨27, 1478492043876, 64, 799999989888⟩
  | 28 => ⟨28, 699899999988, 0, 699899999988⟩
  | 29 => ⟨29, 598998999999, 0, 598998999999⟩
  | 30 => ⟨30, 2499830421420, 49, 499989999999⟩
  | 31 => ⟨31, 499999999998, 0, 499999999998⟩
  | 32 => ⟨32, 799999989888, 0, 799999989888⟩
  | 33 => ⟨33, 669999999999, 0, 669999999999⟩
  | 34 => ⟨34, 599899999998, 0, 599899999998⟩
  | 35 => ⟨35, 799999999995, 0, 799999999995⟩
  | 36 => ⟨36, 1921958059608, 64, 799999989888⟩
  | 37 => ⟨37, 777999999999, 0, 777999999999⟩
  | 38 => ⟨38, 599999989998, 0, 599999989998⟩
  | 39 => ⟨39, 599898999999, 0, 599898999999⟩
  | 40 => ⟨40, 5999999999880, 0, 5999999999880⟩
  | 41 => ⟨41, 698799999999, 0, 698799999999⟩
  | 42 => ⟨42, 689998999998, 0, 689998999998⟩
  | 43 => ⟨43, 579999999999, 0, 579999999999⟩
  | 44 => ⟨44, 699999999996, 0, 699999999996⟩
  | 45 => ⟨45, 2449905012045, 46, 699998999898⟩
  | 46 => ⟨46, 699998999898, 0, 699998999898⟩
  | 47 => ⟨47, 599899999989, 0, 599899999989⟩
  | 48 => ⟨48, 699999999888, 0, 699999999888⟩
  | 49 => ⟨49, 499989999999, 0, 499989999999⟩
  | 50 => ⟨50, 7999999999950, 0, 7999999999950⟩
  | 51 => ⟨51, 499999998999, 0, 499999998999⟩
  | 52 => ⟨52, 689999999988, 0, 689999999988⟩
  | 53 => ⟨53, 589999989999, 0, 589999989999⟩
  | 54 => ⟨54, 2777138276562, 64, 799999989888⟩
  | 55 => ⟨55, 1699999999995, 0, 1699999999995⟩
  | 56 => ⟨56, 699999999888, 0, 699999999888⟩
  | 57 => ⟨57, 499999998999, 0, 499999998999⟩
  | 58 => ⟨58, 599999999988, 0, 599999999988⟩
  | 59 => ⟨59, 499999999989, 0, 499999999989⟩
  | 60 => ⟨60, 4999999999980, 0, 4999999999980⟩
  | 61 => ⟨61, 689989998999, 0, 689989998999⟩
  | 62 => ⟨62, 499999999998, 0, 499999999998⟩
  | 63 => ⟨63, 3029595936318, 64, 799999989888⟩
  | 64 => ⟨64, 799999989888, 0, 799999989888⟩
  | 65 => ⟨65, 998989999995, 0, 998989999995⟩
  | 66 => ⟨66, 679999999998, 0, 679999999998⟩
  | 67 => ⟨67, 499999999989, 0, 499999999989⟩
  | 68 => ⟨68, 699998999988, 0, 699998999988⟩
  | 69 => ⟨69, 598999899999, 0, 598999899999⟩
  | 70 => ⟨70, 4999899999990, 0, 4999899999990⟩
  | 71 => ⟨71, 689979999999, 0, 689979999999⟩
  | 72 => ⟨72, 3605929198272, 64, 799999989888⟩
  | 73 => ⟨73, 678999999999, 0, 678999999999⟩
  | 74 => ⟨74, 778999999998, 0, 778999999998⟩
  | 75 => ⟨75, 999999999975, 0, 999999999975⟩
  | 76 => ⟨76, 789989999988, 0, 789989999988⟩
  | 77 => ⟨77, 689997999999, 0, 689997999999⟩
  | 78 => ⟨78, 599899999998, 0, 599899999998⟩
  | 79 => ⟨79, 599999989899, 0, 599999989899⟩
  | 80 => ⟨80, 6999999998880, 0, 6999999998880⟩
  | 81 => ⟨81, 3806810795907, 64, 799999989888⟩
  | 82 => ⟨82, 789979999998, 0, 789979999998⟩
  | 83 => ⟨83, 589989999999, 0, 589989999999⟩
  | 84 => ⟨84, 699899999988, 0, 699899999988⟩
  | 85 => ⟨85, 899989999995, 0, 899989999995⟩
  | 86 => ⟨86, 699989998998, 0, 699989998998⟩
  | 87 => ⟨87, 598998999999, 0, 598998999999⟩
  | 88 => ⟨88, 789999999888, 0, 789999999888⟩
  | 89 => ⟨89, 699998998899, 0, 699998998899⟩
  | 90 => ⟨90, 4435231981050, 46, 699998999898⟩
  | 91 => ⟨91, 699699999999, 0, 699699999999⟩
  | 92 => ⟨92, 798998999988, 0, 798998999988⟩
  | 93 => ⟨93, 499999999998, 0, 499999999998⟩
  | 94 => ⟨94, 599999989998, 0, 599999989998⟩
  | 95 => ⟨95, 989999998995, 0, 989999998995⟩
  | 96 => ⟨96, 799999989888, 0, 799999989888⟩
  | 97 => ⟨97, 689899999998, 0, 689899999998⟩
  | 98 => ⟨98, 698999998998, 0, 698999998998⟩
  | 99 => ⟨99, 4609827548271, 64, 799999989888⟩
  | 100 => ⟨100, 23665483143500, 51, 499999998999⟩
  | 101 => ⟨101, 696999999999, 0, 696999999999⟩
  | 102 => ⟨102, 599899999998, 0, 599899999998⟩
  | 104 => ⟨104, 799999999968, 0, 799999999968⟩
  | 109 => ⟨109, 689999899899, 0, 689999899899⟩
  | _ => ⟨0, 0, 0, 0⟩

private theorem c2 : checked scope103 (row103 2) = true := by decide +kernel
private theorem c3 : checked scope103 (row103 3) = true := by decide +kernel
private theorem c4 : checked scope103 (row103 4) = true := by decide +kernel
private theorem c5 : checked scope103 (row103 5) = true := by decide +kernel
private theorem c6 : checked scope103 (row103 6) = true := by decide +kernel
private theorem c7 : checked scope103 (row103 7) = true := by decide +kernel
private theorem c8 : checked scope103 (row103 8) = true := by decide +kernel
private theorem c9 : checked scope103 (row103 9) = true := by decide +kernel
private theorem c10 : checked scope103 (row103 10) = true := by decide +kernel
private theorem c11 : checked scope103 (row103 11) = true := by decide +kernel
private theorem c12 : checked scope103 (row103 12) = true := by decide +kernel
private theorem c13 : checked scope103 (row103 13) = true := by decide +kernel
private theorem c14 : checked scope103 (row103 14) = true := by decide +kernel
private theorem c15 : checked scope103 (row103 15) = true := by decide +kernel
private theorem c16 : checked scope103 (row103 16) = true := by decide +kernel
private theorem c17 : checked scope103 (row103 17) = true := by decide +kernel
private theorem c18 : checked scope103 (row103 18) = true := by decide +kernel
private theorem c19 : checked scope103 (row103 19) = true := by decide +kernel
private theorem c20 : checked scope103 (row103 20) = true := by decide +kernel
private theorem c21 : checked scope103 (row103 21) = true := by decide +kernel
private theorem c22 : checked scope103 (row103 22) = true := by decide +kernel
private theorem c23 : checked scope103 (row103 23) = true := by decide +kernel
private theorem c24 : checked scope103 (row103 24) = true := by decide +kernel
private theorem c25 : checked scope103 (row103 25) = true := by decide +kernel
private theorem c26 : checked scope103 (row103 26) = true := by decide +kernel
private theorem c27 : checked scope103 (row103 27) = true := by decide +kernel
private theorem c28 : checked scope103 (row103 28) = true := by decide +kernel
private theorem c29 : checked scope103 (row103 29) = true := by decide +kernel
private theorem c30 : checked scope103 (row103 30) = true := by decide +kernel
private theorem c31 : checked scope103 (row103 31) = true := by decide +kernel
private theorem c32 : checked scope103 (row103 32) = true := by decide +kernel
private theorem c33 : checked scope103 (row103 33) = true := by decide +kernel
private theorem c34 : checked scope103 (row103 34) = true := by decide +kernel
private theorem c35 : checked scope103 (row103 35) = true := by decide +kernel
private theorem c36 : checked scope103 (row103 36) = true := by decide +kernel
private theorem c37 : checked scope103 (row103 37) = true := by decide +kernel
private theorem c38 : checked scope103 (row103 38) = true := by decide +kernel
private theorem c39 : checked scope103 (row103 39) = true := by decide +kernel
private theorem c40 : checked scope103 (row103 40) = true := by decide +kernel
private theorem c41 : checked scope103 (row103 41) = true := by decide +kernel
private theorem c42 : checked scope103 (row103 42) = true := by decide +kernel
private theorem c43 : checked scope103 (row103 43) = true := by decide +kernel
private theorem c44 : checked scope103 (row103 44) = true := by decide +kernel
private theorem c45 : checked scope103 (row103 45) = true := by decide +kernel
private theorem c46 : checked scope103 (row103 46) = true := by decide +kernel
private theorem c47 : checked scope103 (row103 47) = true := by decide +kernel
private theorem c48 : checked scope103 (row103 48) = true := by decide +kernel
private theorem c49 : checked scope103 (row103 49) = true := by decide +kernel
private theorem c50 : checked scope103 (row103 50) = true := by decide +kernel
private theorem c51 : checked scope103 (row103 51) = true := by decide +kernel
private theorem c52 : checked scope103 (row103 52) = true := by decide +kernel
private theorem c53 : checked scope103 (row103 53) = true := by decide +kernel
private theorem c54 : checked scope103 (row103 54) = true := by decide +kernel
private theorem c55 : checked scope103 (row103 55) = true := by decide +kernel
private theorem c56 : checked scope103 (row103 56) = true := by decide +kernel
private theorem c57 : checked scope103 (row103 57) = true := by decide +kernel
private theorem c58 : checked scope103 (row103 58) = true := by decide +kernel
private theorem c59 : checked scope103 (row103 59) = true := by decide +kernel
private theorem c60 : checked scope103 (row103 60) = true := by decide +kernel
private theorem c61 : checked scope103 (row103 61) = true := by decide +kernel
private theorem c62 : checked scope103 (row103 62) = true := by decide +kernel
private theorem c63 : checked scope103 (row103 63) = true := by decide +kernel
private theorem c64 : checked scope103 (row103 64) = true := by decide +kernel
private theorem c65 : checked scope103 (row103 65) = true := by decide +kernel
private theorem c66 : checked scope103 (row103 66) = true := by decide +kernel
private theorem c67 : checked scope103 (row103 67) = true := by decide +kernel
private theorem c68 : checked scope103 (row103 68) = true := by decide +kernel
private theorem c69 : checked scope103 (row103 69) = true := by decide +kernel
private theorem c70 : checked scope103 (row103 70) = true := by decide +kernel
private theorem c71 : checked scope103 (row103 71) = true := by decide +kernel
private theorem c72 : checked scope103 (row103 72) = true := by decide +kernel
private theorem c73 : checked scope103 (row103 73) = true := by decide +kernel
private theorem c74 : checked scope103 (row103 74) = true := by decide +kernel
private theorem c75 : checked scope103 (row103 75) = true := by decide +kernel
private theorem c76 : checked scope103 (row103 76) = true := by decide +kernel
private theorem c77 : checked scope103 (row103 77) = true := by decide +kernel
private theorem c78 : checked scope103 (row103 78) = true := by decide +kernel
private theorem c79 : checked scope103 (row103 79) = true := by decide +kernel
private theorem c80 : checked scope103 (row103 80) = true := by decide +kernel
private theorem c81 : checked scope103 (row103 81) = true := by decide +kernel
private theorem c82 : checked scope103 (row103 82) = true := by decide +kernel
private theorem c83 : checked scope103 (row103 83) = true := by decide +kernel
private theorem c84 : checked scope103 (row103 84) = true := by decide +kernel
private theorem c85 : checked scope103 (row103 85) = true := by decide +kernel
private theorem c86 : checked scope103 (row103 86) = true := by decide +kernel
private theorem c87 : checked scope103 (row103 87) = true := by decide +kernel
private theorem c88 : checked scope103 (row103 88) = true := by decide +kernel
private theorem c89 : checked scope103 (row103 89) = true := by decide +kernel
private theorem c90 : checked scope103 (row103 90) = true := by decide +kernel
private theorem c91 : checked scope103 (row103 91) = true := by decide +kernel
private theorem c92 : checked scope103 (row103 92) = true := by decide +kernel
private theorem c93 : checked scope103 (row103 93) = true := by decide +kernel
private theorem c94 : checked scope103 (row103 94) = true := by decide +kernel
private theorem c95 : checked scope103 (row103 95) = true := by decide +kernel
private theorem c96 : checked scope103 (row103 96) = true := by decide +kernel
private theorem c97 : checked scope103 (row103 97) = true := by decide +kernel
private theorem c98 : checked scope103 (row103 98) = true := by decide +kernel
private theorem c99 : checked scope103 (row103 99) = true := by decide +kernel
private theorem c100 : checked scope103 (row103 100) = true := by decide +kernel
private theorem c101 : checked scope103 (row103 101) = true := by decide +kernel
private theorem c102 : checked scope103 (row103 102) = true := by decide +kernel
private theorem c104 : checked scope103 (row103 104) = true := by decide +kernel
private theorem c109 : checked scope103 (row103 109) = true := by decide +kernel

theorem rows103 : Rows 103 (drivers scope103) := by
  constructor
  · decide +kernel
  · intro d hd
    have lim : d ∈ Finset.Icc 2 109 := (Finset.mem_sdiff.mp hd).1
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp lim
    have correct : checked scope103 (row103 d) = true := by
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
      · exact ((by decide +kernel : 103 ∉ drivers scope103) hd).elim
      · exact c104
      · exact ((by decide +kernel : 105 ∉ drivers scope103) hd).elim
      · exact ((by decide +kernel : 106 ∉ drivers scope103) hd).elim
      · exact ((by decide +kernel : 107 ∉ drivers scope103) hd).elim
      · exact ((by decide +kernel : 108 ∉ drivers scope103) hd).elim
      · exact c109
    have key : ∀ i : Fin 110, i.val ∈ drivers scope103 → (row103 i.val).d = i.val := by
      decide +kernel
    have id : (row103 d).d = d := key ⟨d, by omega⟩ hd
    obtain ⟨barrier, closed⟩ := checked_row scope103 (row103 d) correct
    rw [id] at barrier closed
    exact ⟨(row103 d).L, barrier, closed⟩

/-- Larger prime terms preceding 103 belong to this explicit list. -/
theorem larger_prime_before_103 {i j : ℕ} (hit : x j = 103) (prime : (x i).Prime)
    (large : 103 < x i) (earlier : i < j) : x i = 109 := by
  have mem := prime_predecessor_mem rows103 prime rfl hit earlier
  have lim : x i ∈ Finset.Icc 2 109 := (Finset.mem_sdiff.mp mem).1
  have hi := (Finset.mem_Icc.mp lim).2
  have bound : ∀ q : Fin 110, q.val ∈ drivers scope103 → q.val.Prime →
      103 < q.val → q.val = 109 := by decide +kernel
  exact bound ⟨x i, by omega⟩ mem prime large

#print axioms rows103
#print axioms larger_prime_before_103

end DigitMultiple.Certificate.Extended
