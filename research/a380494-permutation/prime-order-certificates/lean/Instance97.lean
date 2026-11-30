import Rows97

/-!
The 98 finite witnesses below are the rows for 97 in the A380494 certificate's
`bounds.tsv`. The packed arithmetic and final order assertion are replayed by
the Lean kernel.
-/

namespace DigitMultiple.Certificate

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

/-- Cutoff, intermediate driver (zero for direct barriers), and target witness
for each driver. The default is unused. -/
private def row97 : ℕ → TableRow
  | 2 => ⟨2, 76112976434, 51, 79999999899⟩
  | 3 => ⟨3, 38392818411, 49, 79999999989⟩
  | 4 => ⟨4, 89999999988, 0, 89999999988⟩
  | 5 => ⟨5, 192153355565, 51, 79999999899⟩
  | 6 => ⟨6, 77040591582, 49, 79999999989⟩
  | 7 => ⟨7, 79989999999, 0, 79989999999⟩
  | 8 => ⟨8, 99999999888, 0, 99999999888⟩
  | 9 => ⟨9, 51756516045, 46, 99899989998⟩
  | 10 => ⟨10, 383928184110, 49, 79999999989⟩
  | 11 => ⟨11, 339999999999, 0, 339999999999⟩
  | 12 => ⟨12, 89999999988, 0, 89999999988⟩
  | 13 => ⟨13, 79989999999, 0, 79989999999⟩
  | 14 => ⟨14, 88999999998, 0, 88999999998⟩
  | 15 => ⟨15, 194604259080, 49, 79999999989⟩
  | 16 => ⟨16, 99999999888, 0, 99999999888⟩
  | 17 => ⟨17, 79999999899, 0, 79999999899⟩
  | 18 => ⟨18, 112477742442, 46, 99899989998⟩
  | 19 => ⟨19, 88999999899, 0, 88999999899⟩
  | 20 => ⟨20, 761129764340, 51, 79999999899⟩
  | 21 => ⟨21, 79989999999, 0, 79989999999⟩
  | 22 => ⟨22, 349999999998, 0, 349999999998⟩
  | 23 => ⟨23, 88999999899, 0, 88999999899⟩
  | 24 => ⟨24, 99999999888, 0, 99999999888⟩
  | 25 => ⟨25, 399999999975, 0, 399999999975⟩
  | 26 => ⟨26, 88999999998, 0, 88999999998⟩
  | 27 => ⟨27, 172128730590, 46, 99899989998⟩
  | 28 => ⟨28, 189998999988, 0, 189998999988⟩
  | 29 => ⟨29, 78999999999, 0, 78999999999⟩
  | 30 => ⟨30, 383928184110, 49, 79999999989⟩
  | 31 => ⟨31, 79999998999, 0, 79999998999⟩
  | 32 => ⟨32, 199999989888, 0, 199999989888⟩
  | 33 => ⟨33, 339999999999, 0, 339999999999⟩
  | 34 => ⟨34, 89899999998, 0, 89899999998⟩
  | 35 => ⟨35, 299989999995, 0, 299989999995⟩
  | 36 => ⟨36, 229214151684, 46, 99899989998⟩
  | 37 => ⟨37, 89799999999, 0, 89799999999⟩
  | 38 => ⟨38, 89999899998, 0, 89999899998⟩
  | 39 => ⟨39, 79989999999, 0, 79989999999⟩
  | 40 => ⟨40, 899999999880, 0, 899999999880⟩
  | 41 => ⟨41, 99789999999, 0, 99789999999⟩
  | 42 => ⟨42, 88999999998, 0, 88999999998⟩
  | 43 => ⟨43, 79999998999, 0, 79999998999⟩
  | 44 => ⟨44, 369999999996, 0, 369999999996⟩
  | 45 => ⟨45, 271447221825, 46, 99899989998⟩
  | 46 => ⟨46, 99899989998, 0, 99899989998⟩
  | 47 => ⟨47, 97989999999, 0, 97989999999⟩
  | 48 => ⟨48, 99999999888, 0, 99999999888⟩
  | 49 => ⟨49, 79999999989, 0, 79999999989⟩
  | 50 => ⟨50, 1921533555650, 51, 79999999899⟩
  | 51 => ⟨51, 79999999899, 0, 79999999899⟩
  | 52 => ⟨52, 99999999996, 0, 99999999996⟩
  | 53 => ⟨53, 79989999999, 0, 79989999999⟩
  | 54 => ⟨54, 357431164236, 46, 99899989998⟩
  | 55 => ⟨55, 379999999995, 0, 379999999995⟩
  | 56 => ⟨56, 199989999888, 0, 199989999888⟩
  | 57 => ⟨57, 88999999899, 0, 88999999899⟩
  | 58 => ⟨58, 189989899998, 0, 189989899998⟩
  | 59 => ⟨59, 88899999999, 0, 88899999999⟩
  | 60 => ⟨60, 770405915820, 49, 79999999989⟩
  | 61 => ⟨61, 88989999999, 0, 88989999999⟩
  | 62 => ⟨62, 99999999888, 0, 99999999888⟩
  | 63 => ⟨63, 443150199513, 46, 99899989998⟩
  | 64 => ⟨64, 199999989888, 0, 199999989888⟩
  | 65 => ⟨65, 397999999995, 0, 397999999995⟩
  | 66 => ⟨66, 349999999998, 0, 349999999998⟩
  | 67 => ⟨67, 79989999999, 0, 79989999999⟩
  | 68 => ⟨68, 189998999988, 0, 189998999988⟩
  | 69 => ⟨69, 88999999899, 0, 88999999899⟩
  | 70 => ⟨70, 799899999990, 0, 799899999990⟩
  | 71 => ⟨71, 89899998999, 0, 89899998999⟩
  | 72 => ⟨72, 506211970824, 46, 99899989998⟩
  | 73 => ⟨73, 89889999999, 0, 89889999999⟩
  | 74 => ⟨74, 556999999998, 0, 556999999998⟩
  | 75 => ⟨75, 399999999975, 0, 399999999975⟩
  | 76 => ⟨76, 198899999988, 0, 198899999988⟩
  | 77 => ⟨77, 359898999999, 0, 359898999999⟩
  | 78 => ⟨78, 88999999998, 0, 88999999998⟩
  | 79 => ⟨79, 89999997999, 0, 89999997999⟩
  | 80 => ⟨80, 999999998880, 0, 999999998880⟩
  | 81 => ⟨81, 614132725419, 46, 99899989998⟩
  | 82 => ⟨82, 179899999998, 0, 179899999998⟩
  | 83 => ⟨83, 89997999999, 0, 89997999999⟩
  | 84 => ⟨84, 189998999988, 0, 189998999988⟩
  | 85 => ⟨85, 299999989995, 0, 299999989995⟩
  | 86 => ⟨86, 179999899998, 0, 179999899998⟩
  | 87 => ⟨87, 78999999999, 0, 78999999999⟩
  | 88 => ⟨88, 379999999896, 0, 379999999896⟩
  | 89 => ⟨89, 98998899999, 0, 98998899999⟩
  | 90 => ⟨90, 517565160450, 46, 99899989998⟩
  | 91 => ⟨91, 79989999999, 0, 79989999999⟩
  | 92 => ⟨92, 179999999988, 0, 179999999988⟩
  | 93 => ⟨93, 79999998999, 0, 79999998999⟩
  | 94 => ⟨94, 99999889998, 0, 99999889998⟩
  | 95 => ⟨95, 298999999995, 0, 298999999995⟩
  | 96 => ⟨96, 199999989888, 0, 199999989888⟩
  | 98 => ⟨98, 99898999998, 0, 99898999998⟩
  | 99 => ⟨99, 842046307146, 46, 99899989998⟩
  | 100 => ⟨100, 3839281841100, 49, 79999999989⟩
  | _ => ⟨0, 0, 0, 0⟩

private theorem c2 : checked (row97 2) = true := by decide +kernel
private theorem c3 : checked (row97 3) = true := by decide +kernel
private theorem c4 : checked (row97 4) = true := by decide +kernel
private theorem c5 : checked (row97 5) = true := by decide +kernel
private theorem c6 : checked (row97 6) = true := by decide +kernel
private theorem c7 : checked (row97 7) = true := by decide +kernel
private theorem c8 : checked (row97 8) = true := by decide +kernel
private theorem c9 : checked (row97 9) = true := by decide +kernel
private theorem c10 : checked (row97 10) = true := by decide +kernel
private theorem c11 : checked (row97 11) = true := by decide +kernel
private theorem c12 : checked (row97 12) = true := by decide +kernel
private theorem c13 : checked (row97 13) = true := by decide +kernel
private theorem c14 : checked (row97 14) = true := by decide +kernel
private theorem c15 : checked (row97 15) = true := by decide +kernel
private theorem c16 : checked (row97 16) = true := by decide +kernel
private theorem c17 : checked (row97 17) = true := by decide +kernel
private theorem c18 : checked (row97 18) = true := by decide +kernel
private theorem c19 : checked (row97 19) = true := by decide +kernel
private theorem c20 : checked (row97 20) = true := by decide +kernel
private theorem c21 : checked (row97 21) = true := by decide +kernel
private theorem c22 : checked (row97 22) = true := by decide +kernel
private theorem c23 : checked (row97 23) = true := by decide +kernel
private theorem c24 : checked (row97 24) = true := by decide +kernel
private theorem c25 : checked (row97 25) = true := by decide +kernel
private theorem c26 : checked (row97 26) = true := by decide +kernel
private theorem c27 : checked (row97 27) = true := by decide +kernel
private theorem c28 : checked (row97 28) = true := by decide +kernel
private theorem c29 : checked (row97 29) = true := by decide +kernel
private theorem c30 : checked (row97 30) = true := by decide +kernel
private theorem c31 : checked (row97 31) = true := by decide +kernel
private theorem c32 : checked (row97 32) = true := by decide +kernel
private theorem c33 : checked (row97 33) = true := by decide +kernel
private theorem c34 : checked (row97 34) = true := by decide +kernel
private theorem c35 : checked (row97 35) = true := by decide +kernel
private theorem c36 : checked (row97 36) = true := by decide +kernel
private theorem c37 : checked (row97 37) = true := by decide +kernel
private theorem c38 : checked (row97 38) = true := by decide +kernel
private theorem c39 : checked (row97 39) = true := by decide +kernel
private theorem c40 : checked (row97 40) = true := by decide +kernel
private theorem c41 : checked (row97 41) = true := by decide +kernel
private theorem c42 : checked (row97 42) = true := by decide +kernel
private theorem c43 : checked (row97 43) = true := by decide +kernel
private theorem c44 : checked (row97 44) = true := by decide +kernel
private theorem c45 : checked (row97 45) = true := by decide +kernel
private theorem c46 : checked (row97 46) = true := by decide +kernel
private theorem c47 : checked (row97 47) = true := by decide +kernel
private theorem c48 : checked (row97 48) = true := by decide +kernel
private theorem c49 : checked (row97 49) = true := by decide +kernel
private theorem c50 : checked (row97 50) = true := by decide +kernel
private theorem c51 : checked (row97 51) = true := by decide +kernel
private theorem c52 : checked (row97 52) = true := by decide +kernel
private theorem c53 : checked (row97 53) = true := by decide +kernel
private theorem c54 : checked (row97 54) = true := by decide +kernel
private theorem c55 : checked (row97 55) = true := by decide +kernel
private theorem c56 : checked (row97 56) = true := by decide +kernel
private theorem c57 : checked (row97 57) = true := by decide +kernel
private theorem c58 : checked (row97 58) = true := by decide +kernel
private theorem c59 : checked (row97 59) = true := by decide +kernel
private theorem c60 : checked (row97 60) = true := by decide +kernel
private theorem c61 : checked (row97 61) = true := by decide +kernel
private theorem c62 : checked (row97 62) = true := by decide +kernel
private theorem c63 : checked (row97 63) = true := by decide +kernel
private theorem c64 : checked (row97 64) = true := by decide +kernel
private theorem c65 : checked (row97 65) = true := by decide +kernel
private theorem c66 : checked (row97 66) = true := by decide +kernel
private theorem c67 : checked (row97 67) = true := by decide +kernel
private theorem c68 : checked (row97 68) = true := by decide +kernel
private theorem c69 : checked (row97 69) = true := by decide +kernel
private theorem c70 : checked (row97 70) = true := by decide +kernel
private theorem c71 : checked (row97 71) = true := by decide +kernel
private theorem c72 : checked (row97 72) = true := by decide +kernel
private theorem c73 : checked (row97 73) = true := by decide +kernel
private theorem c74 : checked (row97 74) = true := by decide +kernel
private theorem c75 : checked (row97 75) = true := by decide +kernel
private theorem c76 : checked (row97 76) = true := by decide +kernel
private theorem c77 : checked (row97 77) = true := by decide +kernel
private theorem c78 : checked (row97 78) = true := by decide +kernel
private theorem c79 : checked (row97 79) = true := by decide +kernel
private theorem c80 : checked (row97 80) = true := by decide +kernel
private theorem c81 : checked (row97 81) = true := by decide +kernel
private theorem c82 : checked (row97 82) = true := by decide +kernel
private theorem c83 : checked (row97 83) = true := by decide +kernel
private theorem c84 : checked (row97 84) = true := by decide +kernel
private theorem c85 : checked (row97 85) = true := by decide +kernel
private theorem c86 : checked (row97 86) = true := by decide +kernel
private theorem c87 : checked (row97 87) = true := by decide +kernel
private theorem c88 : checked (row97 88) = true := by decide +kernel
private theorem c89 : checked (row97 89) = true := by decide +kernel
private theorem c90 : checked (row97 90) = true := by decide +kernel
private theorem c91 : checked (row97 91) = true := by decide +kernel
private theorem c92 : checked (row97 92) = true := by decide +kernel
private theorem c93 : checked (row97 93) = true := by decide +kernel
private theorem c94 : checked (row97 94) = true := by decide +kernel
private theorem c95 : checked (row97 95) = true := by decide +kernel
private theorem c96 : checked (row97 96) = true := by decide +kernel
private theorem c98 : checked (row97 98) = true := by decide +kernel
private theorem c99 : checked (row97 99) = true := by decide +kernel
private theorem c100 : checked (row97 100) = true := by decide +kernel

/-- Every driver in the invariant has its row, and all 98 arithmetic checks pass. -/
theorem rows97 : Rows 97 drivers97 := by
  constructor
  · decide +kernel
  · intro d hd
    have hm := Finset.mem_erase.mp hd
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm.2
    have excluded := hm.1
    have correct : checked (row97 d) = true := by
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
      · exact (excluded rfl).elim
      · exact c98
      · exact c99
      · exact c100
    have key : ∀ i : Fin 101, i.val ∈ drivers97 → (row97 i.val).d = i.val := by decide +kernel
    have id : (row97 d).d = d := key ⟨d, by omega⟩ hd
    obtain ⟨barrier,closed⟩ := checked_row (row97 d) correct
    rw [id] at barrier closed
    exact ⟨(row97 d).L, barrier, closed⟩

/-- In the canonical sequence, the term 97 precedes every larger prime. -/
theorem ninety_seven_before_every_larger_prime {i j : ℕ} (hit : x i = 97)
    (prime : (x j).Prime) (large : 97 < x j) : i < j := by
  apply before_all_larger rows97 _ hit prime large
  intro q hq hp
  have hi := (Finset.mem_Icc.mp (Finset.mem_erase.mp hq).2).2
  by_contra! h
  interval_cases q <;> norm_num at hp

#print axioms rows97
#print axioms ninety_seven_before_every_larger_prime

end DigitMultiple.Certificate
