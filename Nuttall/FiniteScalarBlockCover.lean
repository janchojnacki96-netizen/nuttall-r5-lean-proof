import Nuttall.FiniteRankBlockCover
import Nuttall.ThetaKnot

namespace Nuttall

open scoped BigOperators

/-- The rank endpoints, cutoff in hundredths, and reusable index endpoints
reported for one scalar row of the intermediate-rank certificate. -/
structure ScalarRankBlock where
  firstRank : ℕ
  lastRank : ℕ
  cutoffHundredths : ℕ
  firstIndex : ℕ
  cutoffIndex : ℕ
  deriving DecidableEq

noncomputable def ScalarRankBlock.cutoff (row : ScalarRankBlock) : ℝ :=
  (row.cutoffHundredths : ℝ) / 100

private def cutoffExpTaylor (b : ℕ) : ℚ :=
  ∑ j ∈ Finset.range 16, ((b:ℚ)/800)^j / (j.factorial : ℚ)

private def cutoffExpLower (b : ℕ) : ℚ :=
  max 0 (cutoffExpTaylor b - 1/10^12)

private def cutoffExpUpper (b : ℕ) : ℚ :=
  cutoffExpTaylor b + 1/10^12

private theorem cutoffExpTaylor_bounds {b : ℕ} (hb : b ≤ 800) :
    (cutoffExpLower b : ℝ) ≤ Real.exp ((b:ℝ)/800) ∧
      Real.exp ((b:ℝ)/800) ≤ (cutoffExpUpper b : ℝ) := by
  have hb' : (b:ℝ) ≤ 800 := by exact_mod_cast hb
  have hx : |(b:ℝ)/800| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h := Real.exp_bound (n := 16) hx (by decide)
  have hcast : (cutoffExpTaylor b : ℝ) =
      ∑ j ∈ Finset.range 16, ((b:ℝ)/800)^j / (j.factorial : ℝ) := by
    simp only [cutoffExpTaylor, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat]
  rw [← hcast] at h
  have hbound : |Real.exp ((b:ℝ)/800) - (cutoffExpTaylor b : ℝ)| ≤ (1:ℝ)/10^12 := by
    refine h.trans ?_
    calc
      _ ≤ (1:ℝ)^16 * ((16:ℝ)+1) / ((Nat.factorial 16:ℝ)*16) := by
        have hh := pow_le_pow_left₀ (abs_nonneg _) hx 16
        have hm := mul_le_mul_of_nonneg_right hh
          (by positivity : (0:ℝ) ≤ 17/((Nat.factorial 16:ℝ)*16))
        norm_num only [Nat.cast_succ, Nat.cast_ofNat] at hm ⊢
        simpa only [← mul_div_assoc, show (16:ℝ)+1 = 17 by norm_num] using hm
      _ ≤ _ := by norm_num [Nat.factorial]
  have hab := abs_le.mp hbound
  constructor
  · rw [cutoffExpLower, Rat.cast_mono.map_max]
    push_cast
    exact max_le (Real.exp_pos _).le (by linarith only [hab.1, hab.2])
  · unfold cutoffExpUpper
    push_cast
    linarith only [hab.1, hab.2]

/-- Integer cutoff-index verification with a rational enclosure of the
exponential. All powers in this checker are exact rational powers. -/
def checkScalarCutoffIndex (b K : ℕ) : Bool :=
  decide (b ≤ 800) &&
  decide ((K:ℚ) ≤ cutoffExpLower b ^ 16) &&
  decide (cutoffExpUpper b ^ 16 < (K:ℚ) + 1)

theorem scalarCutoffIndex_bounds {b K : ℕ} (h : checkScalarCutoffIndex b K = true) :
    (K:ℝ) ≤ Real.exp (2*((b:ℝ)/100)) ∧ Real.exp (2*((b:ℝ)/100)) < (K:ℝ) + 1 := by
  simp only [checkScalarCutoffIndex, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hlo⟩, hhi⟩ := h
  obtain ⟨hl, hh⟩ := cutoffExpTaylor_bounds hb
  have hlo' : (K:ℝ) ≤ (cutoffExpLower b : ℝ)^16 := by exact_mod_cast hlo
  have hhi' : (cutoffExpUpper b : ℝ)^16 < (K:ℝ) + 1 := by exact_mod_cast hhi
  have hl₀ : 0 ≤ (cutoffExpLower b : ℝ) := by
    rw [cutoffExpLower, Rat.cast_mono.map_max, Rat.cast_zero]
    exact le_max_left _ _
  have he : Real.exp (2*((b:ℝ)/100)) = Real.exp ((b:ℝ)/800)^16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  exact ⟨hlo'.trans (pow_le_pow_left₀ hl₀ hl 16),
    (pow_le_pow_left₀ (Real.exp_pos _).le hh 16).trans_lt hhi'⟩

/-- Check the rank partition and require that each replay starts at the
previous cutoff index, including that index. -/
def checkScalarBlockCover (first past startIndex : ℕ) : List ScalarRankBlock → Bool
  | [] => first == past
  | row :: rows =>
    (row.firstRank == first) && decide (first ≤ row.lastRank) &&
    (row.firstIndex == startIndex) && decide (startIndex ≤ row.cutoffIndex) &&
    checkScalarCutoffIndex row.cutoffHundredths row.cutoffIndex &&
    checkScalarBlockCover (row.lastRank+1) past row.cutoffIndex rows

/-- A prefix can be reused at every later rank if its central estimate
was proved with only a lower bound on the rank. Each new row explicitly
rechecks the join index and extends the prefix to its own cutoff. -/
theorem scalarBlockCover_of_check {rows : List ScalarRankBlock} {first past startIndex : ℕ}
    {P : ℕ → ℝ → Prop}
    (hcheck : checkScalarBlockCover first past startIndex rows = true)
    (hprefix : ∀ r ≥ first, ∀ u > 0, lastActiveTheta u < startIndex → P r u)
    (hreplay : ∀ row ∈ rows, ∀ r ≥ row.firstRank, ∀ u > 0, u ≤ row.cutoff →
      row.firstIndex ≤ lastActiveTheta u → lastActiveTheta u ≤ row.cutoffIndex → P r u)
    {r : ℕ} (hr₀ : first ≤ r) (hr₁ : r < past) :
    ∃ row ∈ rows, row.firstRank ≤ r ∧ r ≤ row.lastRank ∧
      ∀ u > 0, u ≤ row.cutoff → P r u := by
  induction rows generalizing first startIndex with
  | nil =>
    simp [checkScalarBlockCover] at hcheck
    omega
  | cons row rows ih =>
    simp only [checkScalarBlockCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨hrank, horder⟩, hstart⟩, _⟩, hidx⟩, hrows⟩ := hcheck
    obtain ⟨hflo, hfhi⟩ := scalarCutoffIndex_bounds hidx
    have covered (r' : ℕ) (hr' : first ≤ r') (u : ℝ) (hu : 0 < u)
        (hub : u ≤ row.cutoff) : P r' u := by
      by_cases h : lastActiveTheta u < startIndex
      · exact hprefix r' hr' u hu h
      · exact hreplay row (by simp) r' (hrank.trans_le hr') u hu hub
          (hstart.trans_le (le_of_not_gt h)) (lastActiveTheta_le_cutoff_index hub hfhi)
    by_cases h : r ≤ row.lastRank
    · exact ⟨row, by simp, hrank.trans_le hr₀, h, covered r hr₀⟩
    · have hr' : row.lastRank + 1 ≤ r := by omega
      obtain ⟨next, hn, hnl, hnh, hc⟩ := ih hrows
        (fun r' h' u hu hlast => covered r' (by omega) u hu
          (le_cutoff_of_lastActiveTheta_lt hlast hflo))
        (fun next hn => hreplay next (List.mem_cons_of_mem _ hn)) hr'
      exact ⟨next, List.mem_cons_of_mem _ hn, hnl, hnh, hc⟩

/-- The 99 scalar rows from upper/wyniki/1450.log. The original cutoff
search uses integer hundredths. -/
def preprintScalarRankBlocks : List ScalarRankBlock := [
  ⟨1450, 1454, 229, 2, 97⟩, ⟨1455, 1459, 229, 97, 97⟩,
  ⟨1460, 1464, 229, 97, 97⟩, ⟨1465, 1469, 229, 97, 97⟩,
  ⟨1470, 1474, 229, 97, 97⟩, ⟨1475, 1479, 229, 97, 97⟩,
  ⟨1480, 1484, 229, 97, 97⟩, ⟨1485, 1489, 229, 97, 97⟩,
  ⟨1490, 1494, 229, 97, 97⟩, ⟨1495, 1499, 229, 97, 97⟩,
  ⟨1500, 1504, 229, 97, 97⟩, ⟨1505, 1509, 230, 97, 99⟩,
  ⟨1510, 1514, 230, 99, 99⟩, ⟨1515, 1519, 230, 99, 99⟩,
  ⟨1520, 1524, 230, 99, 99⟩, ⟨1525, 1529, 230, 99, 99⟩,
  ⟨1530, 1534, 230, 99, 99⟩, ⟨1535, 1539, 230, 99, 99⟩,
  ⟨1540, 1544, 230, 99, 99⟩, ⟨1545, 1549, 230, 99, 99⟩,
  ⟨1550, 1554, 230, 99, 99⟩, ⟨1555, 1559, 230, 99, 99⟩,
  ⟨1560, 1564, 231, 99, 101⟩, ⟨1565, 1569, 231, 101, 101⟩,
  ⟨1570, 1574, 231, 101, 101⟩, ⟨1575, 1579, 231, 101, 101⟩,
  ⟨1580, 1584, 231, 101, 101⟩, ⟨1585, 1589, 231, 101, 101⟩,
  ⟨1590, 1594, 231, 101, 101⟩, ⟨1595, 1599, 231, 101, 101⟩,
  ⟨1600, 1680, 232, 101, 103⟩, ⟨1681, 1765, 234, 103, 107⟩,
  ⟨1766, 1854, 235, 107, 109⟩, ⟨1855, 1947, 236, 109, 112⟩,
  ⟨1948, 2045, 238, 112, 116⟩, ⟨2046, 2148, 239, 116, 119⟩,
  ⟨2149, 2256, 240, 119, 121⟩, ⟨2257, 2369, 242, 121, 126⟩,
  ⟨2370, 2488, 243, 126, 129⟩, ⟨2489, 2613, 244, 129, 131⟩,
  ⟨2614, 2744, 245, 131, 134⟩, ⟨2745, 2882, 247, 134, 139⟩,
  ⟨2883, 3027, 248, 139, 142⟩, ⟨3028, 3179, 249, 142, 145⟩,
  ⟨3180, 3339, 251, 145, 151⟩, ⟨3340, 3507, 252, 151, 154⟩,
  ⟨3508, 3683, 253, 154, 157⟩, ⟨3684, 3868, 255, 157, 164⟩,
  ⟨3869, 4062, 256, 164, 167⟩, ⟨4063, 4266, 257, 167, 170⟩,
  ⟨4267, 4480, 258, 170, 174⟩, ⟨4481, 4705, 260, 174, 181⟩,
  ⟨4706, 4941, 261, 181, 184⟩, ⟨4942, 5189, 262, 184, 188⟩,
  ⟨5190, 5449, 264, 188, 196⟩, ⟨5450, 5722, 265, 196, 200⟩,
  ⟨5723, 6009, 266, 200, 204⟩, ⟨6010, 6310, 268, 204, 212⟩,
  ⟨6311, 6626, 269, 212, 217⟩, ⟨6627, 6958, 270, 217, 221⟩,
  ⟨6959, 7306, 271, 221, 225⟩, ⟨7307, 7672, 273, 225, 235⟩,
  ⟨7673, 8056, 274, 235, 239⟩, ⟨8057, 8459, 275, 239, 244⟩,
  ⟨8460, 8883, 277, 244, 254⟩, ⟨8884, 9328, 278, 254, 259⟩,
  ⟨9329, 9795, 279, 259, 265⟩, ⟨9796, 10285, 280, 265, 270⟩,
  ⟨10286, 10800, 282, 270, 281⟩, ⟨10801, 11341, 283, 281, 287⟩,
  ⟨11342, 11909, 284, 287, 292⟩, ⟨11910, 12505, 286, 292, 304⟩,
  ⟨12506, 13131, 287, 304, 311⟩, ⟨13132, 13788, 288, 311, 317⟩,
  ⟨13789, 14478, 289, 317, 323⟩, ⟨14479, 15202, 291, 323, 336⟩,
  ⟨15203, 15963, 292, 336, 343⟩, ⟨15964, 16762, 293, 343, 350⟩,
  ⟨16763, 17601, 295, 350, 365⟩, ⟨17602, 18482, 296, 365, 372⟩,
  ⟨18483, 19407, 297, 372, 379⟩, ⟨19408, 20378, 298, 379, 387⟩,
  ⟨20379, 28530, 307, 387, 464⟩, ⟨28531, 39943, 316, 464, 555⟩,
  ⟨39944, 55921, 325, 555, 665⟩, ⟨55922, 78290, 334, 665, 796⟩,
  ⟨78291, 109607, 343, 796, 953⟩, ⟨109608, 153451, 351, 953, 1118⟩,
  ⟨153452, 214832, 360, 1118, 1339⟩, ⟨214833, 300766, 369, 1339, 1603⟩,
  ⟨300767, 421073, 378, 1603, 1919⟩, ⟨421074, 589503, 387, 1919, 2298⟩,
  ⟨589504, 825305, 395, 2298, 2697⟩, ⟨825306, 1155428, 404, 2697, 3229⟩,
  ⟨1155429, 1964229, 418, 3229, 4272⟩, ⟨1964230, 3339191, 432, 4272, 5653⟩,
  ⟨3339192, 5676626, 446, 5653, 7480⟩, ⟨5676627, 9650265, 459, 7480, 9701⟩,
  ⟨9650266, 16405452, 473, 9701, 12835⟩
]

theorem preprintScalarRankBlocks_ranks :
    preprintScalarRankBlocks.map (fun row => (row.firstRank, row.lastRank)) =
      preprintRankBlocks.take 99 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem preprintScalarRankBlocks_checked :
    checkScalarBlockCover 1450 16405453 2 preprintScalarRankBlocks = true := by decide +kernel

#print axioms scalarBlockCover_of_check
#print axioms preprintScalarRankBlocks_checked

end Nuttall
