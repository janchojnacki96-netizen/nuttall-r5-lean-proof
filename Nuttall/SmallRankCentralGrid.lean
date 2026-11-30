import Nuttall.SmallShiftMatrixCertificate
import Nuttall.SmallRankFiniteCutoffs

namespace Nuttall

open W5
open scoped Matrix.Norms.L2Operator
open SmallShiftInterval (Box Contains point round)

namespace SmallRankCentralGrid

private def logScale : ℕ := 2^32

private def logUnits (n : ℕ) : ℕ :=
  (#[0, 0, 2977044471, 4718503850, 5954088943, 6912483198, 7695548322,
    8357620451, 8931133415, 9437007701, 9889527670, 10298881775,
    10672592794, 11016373606][n]?).getD 0

private theorem knotLogBins_checked :
    ∀ n ∈ Finset.Icc 2 13, checkScalarLogBin logScale n (logUnits n) = true := by
  decide +kernel

private def cell (H j : ℕ) : QInterval :=
  ⟨(j:ℚ)/H, ((j:ℚ)+1)/H⟩

private def knotInterval (n : ℕ) : QInterval :=
  ⟨(logUnits n:ℚ)/(2*logScale), ((logUnits n:ℚ)+1)/(2*logScale)⟩

private def clippedCell (H b K j : ℕ) : QInterval :=
  let I := cell H j
  ⟨max I.lo (knotInterval K).lo, min I.hi (min (knotInterval (K+1)).hi ((b:ℚ)/100))⟩

private def cellShift (I : QInterval) (n : ℕ) : Box :=
  if n=1 then point 0 else round ((knotInterval n).mul I.inversePositive)

private def firstCell (H K : ℕ) : ℕ := H*logUnits K/(2*logScale)
private def lastCell (H b K : ℕ) : ℕ :=
  min (H*b/100) (H*(logUnits (K+1)+1)/(2*logScale))

private def gridCells (H b K : ℕ) : List ℕ :=
  List.range' (firstCell H K) (lastCell H b K+1-firstCell H K)

def checkCell (r H b K j : ℕ) : Bool :=
  let I := clippedCell H b K j
  decide (I.hi < I.lo) || (decide (0 < I.lo) && (List.range' 1 r).all (fun k =>
    decide (SmallShiftMatrix.score (r+k-2) k K (round I) (cellShift I) < SmallShiftInterval.scale^2)))

/-- Stop subdividing as soon as the enclosing matrix has a strict margin. -/
private def checkTree (r b K : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, H, j => checkCell r H b K j
  | depth+1, H, j => checkCell r H b K j ||
      (checkTree r b K depth (2*H) (2*j) && checkTree r b K depth (2*H) (2*j+1))

/-- Check the initial grid with at most depth dyadic subdivisions per cell. -/
def check (r H b Kmax depth : ℕ) : Bool :=
  (List.range' 3 (Kmax-2)).all (fun K => (gridCells H b K).all (checkTree r b K depth H))

private theorem cell_real (H j : ℕ) (u : ℝ) :
    (cell H j).ContainsReal u ↔ (j:ℝ)/H ≤ u ∧ u ≤ ((j:ℝ)+1)/H := by
  simp only [cell, QInterval.ContainsReal, Rat.cast_div, Rat.cast_natCast, Rat.cast_add,
    Rat.cast_one]

private theorem cell_children {H j : ℕ} {u : ℝ} (hH : 0 < H) (hu : (cell H j).ContainsReal u) :
    (cell (2*H) (2*j)).ContainsReal u ∨ (cell (2*H) (2*j+1)).ContainsReal u := by
  have hH' : 0 < (H:ℝ) := Nat.cast_pos.2 hH
  have hden : (0:ℝ) < 2*(H:ℝ) := by positivity
  rw [cell_real] at hu
  rw [cell_real, cell_real]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hlo := (div_le_iff₀ hH').1 hu.1
  have hhi := (le_div_iff₀ hH').1 hu.2
  by_cases h : u ≤ (2*(j:ℝ)+1)/(2*(H:ℝ))
  · exact Or.inl ⟨(div_le_iff₀ hden).2 (by linarith only [hlo]), h⟩
  · exact Or.inr ⟨le_of_not_ge h, (le_div_iff₀ hden).2 (by linarith only [hhi])⟩

private theorem cell_sound {H : ℕ} (hH : 0 < H) {u : ℝ} (hu : 0 ≤ u) :
    (cell H ⌊(H:ℝ)*u⌋₊).ContainsReal u := by
  have hH' : 0 < (H:ℝ) := Nat.cast_pos.2 hH
  unfold QInterval.ContainsReal cell
  push_cast
  exact ⟨(div_le_iff₀ hH').2 (by
    simpa only [mul_comm] using Nat.floor_le (mul_nonneg hH'.le hu)),
    (le_div_iff₀ hH').2 (by
      simpa only [mul_comm] using (Nat.lt_floor_add_one ((H:ℝ)*u)).le)⟩

private theorem knotInterval_sound {n : ℕ} (hn₂ : 2 ≤ n) (hn₁₃ : n ≤ 13) :
    (knotInterval n).ContainsReal (thetaKnot n) := by
  have h := scalarLogBin_bounds (knotLogBins_checked n (Finset.mem_Icc.mpr ⟨hn₂, hn₁₃⟩))
  have hJ : 0 < (logScale:ℝ) := by norm_num [logScale]
  unfold QInterval.ContainsReal knotInterval thetaKnot
  push_cast
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)).2
    nlinarith only [h.1]
  · apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) (by positivity)).2
    nlinarith only [h.2]

private theorem cellShift_sound {I : QInterval} {n : ℕ} {u : ℝ} (hI : 0 < I.lo)
    (hn : 1 ≤ n) (hN : n ≤ 13) (hu : I.ContainsReal u) :
    Contains (cellShift I n) (thetaKnot n/u) := by
  by_cases hn₁ : n=1
  · subst n
    simpa only [cellShift, ite_true, thetaKnot, Nat.cast_one, Real.log_one, zero_div,
      Int.cast_zero] using SmallShiftInterval.point_contains 0
  · rw [cellShift, ite_eq_right hn₁, div_eq_mul_inv]
    apply SmallShiftInterval.round_contains
    apply QInterval.mul_containsReal (knotInterval_sound (by omega) hN)
    exact QInterval.inversePositive_containsReal hu hI

private theorem knotWindow {K : ℕ} {u : ℝ} (hK : K = lastActiveTheta u) (hL : 3 ≤ K) (hM : K ≤ 12) :
    ((knotInterval K).lo:ℝ) ≤ u ∧ u ≤ ((knotInterval (K+1)).hi:ℝ) := by
  obtain ⟨hl, hh⟩ := scalarIndexWindow (first := K) (last := K) (by omega)
    hK.le hK.ge
  constructor
  · exact (knotInterval_sound (by omega : 2 ≤ K) (by omega)).1.trans
      (by unfold thetaKnot; linarith only [hl])
  · exact (by unfold thetaKnot; push_cast; linarith only [hh] : u ≤ thetaKnot (K+1)).trans
      (knotInterval_sound (by omega : 2 ≤ K+1) (by omega)).2

private theorem clippedCell_sound {H b K j : ℕ} {u : ℝ} (hK : K = lastActiveTheta u)
    (hL : 3 ≤ K) (hM : K ≤ 12) (hub : u ≤ (b:ℝ)/100) (hu : (cell H j).ContainsReal u) :
    (clippedCell H b K j).ContainsReal u := by
  have h := knotWindow hK hL hM
  simpa only [clippedCell, QInterval.ContainsReal, Rat.cast_max, Rat.cast_min,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, max_le_iff, le_min_iff] using
    And.intro (And.intro hu.1 h.1) (And.intro hu.2 (And.intro h.2 hub))

private theorem gridCells_cover {H b : ℕ} {u : ℝ}
    (hub : u ≤ (b:ℝ)/100) (hK₀ : 3 ≤ lastActiveTheta u) (hK₁ : lastActiveTheta u ≤ 12) :
    ⌊(H:ℝ)*u⌋₊ ∈ gridCells H b (lastActiveTheta u) := by
  let K := lastActiveTheta u
  let j := ⌊(H:ℝ)*u⌋₊
  have hA := knotInterval_sound (n := K) (by omega) (by omega)
  have hB := knotInterval_sound (n := K+1) (by omega) (by omega)
  have hK : thetaKnot K < u :=
    (thetaKnot_lt_iff K (by omega) u).2 ((le_lastActiveTheta_iff (by omega) u).1 le_rfl)
  have hnext : u ≤ thetaKnot (K+1) := by
    by_contra! h
    have h' := (le_lastActiveTheta_iff (show 0 < K+1 by omega) u).2
      ((thetaKnot_lt_iff (K+1) (by omega) u).1 h)
    omega
  have hg : 0 ≤ (H:ℝ) := Nat.cast_nonneg _
  have hB₁ : u ≤ (((logUnits (K+1)+1:ℕ):ℝ)/((2*logScale:ℕ):ℝ)) := by
    apply hnext.trans
    simpa only [knotInterval, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
      Rat.cast_mul, Rat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using hB.2
  have hA₁ : (logUnits K:ℝ)/((2*logScale:ℕ):ℝ) ≤ u := by
    apply le_trans _ hK.le
    simpa only [knotInterval, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat,
      Nat.cast_mul, Nat.cast_ofNat] using hA.1
  have hlo : ((H*logUnits K:ℕ):ℝ)/((2*logScale:ℕ):ℝ) ≤ (H:ℝ)*u := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hA₁ hg
  have hhi : (H:ℝ)*u ≤ ((H*(logUnits (K+1)+1):ℕ):ℝ)/((2*logScale:ℕ):ℝ) := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hB₁ hg
  have hcap : (H:ℝ)*u ≤ ((H*b:ℕ):ℝ)/((100:ℕ):ℝ) := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hub hg
  have hF := Nat.floor_le_floor hlo
  have hL := Nat.floor_le_floor hhi
  have hC := Nat.floor_le_floor hcap
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at hF hL hC
  have hfirst : firstCell H K ≤ j := hF
  have hlast : j ≤ lastCell H b K := le_min hC hL
  change j ∈ gridCells H b K
  rw [gridCells, List.mem_range'_1]
  omega

private theorem margin_of_cell {r H b K j p k : ℕ} {u : ℝ}
    (hM : K ≤ 12) (hc : checkCell r H b K j = true)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ r) (hu' : (clippedCell H b K j).ContainsReal u)
    (hK : K = lastActiveTheta u) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  simp only [checkCell, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with h | ⟨hpos, hc⟩
  · have h' : ((clippedCell H b K j).hi:ℝ) < ((clippedCell H b K j).lo:ℝ) := by exact_mod_cast h
    exact False.elim (h'.not_ge (hu'.1.trans hu'.2))
  let M := 2*r-p+k-2
  let q := M+2-r
  have hq₁ : q ∈ List.range' 1 r := by
    rw [List.mem_range'_1]
    dsimp only [q, M]
    omega
  have heq : r+q-2 = M := by dsimp only [q, M]; omega
  have hkq : k ≤ q := by dsimp only [q, M]; omega
  have hqM : q ≤ M+1 := by dsimp only [q]; omega
  have hs := of_decide_eq_true (List.all_eq_true.mp hc q hq₁)
  rw [heq] at hs
  exact SmallShiftMatrix.score_sound hqM hkq
    hK (SmallShiftInterval.round_contains hu')
    (fun n hn => cellShift_sound hpos (Finset.mem_Icc.mp hn).1
      ((Finset.mem_Icc.mp hn).2.trans (hM.trans (by decide))) hu') hs

private theorem margin_of_tree {r H b K j depth p k : ℕ} {u : ℝ}
    (hH : 0 < H) (hL : 3 ≤ K) (hM : K ≤ 12) (hc : checkTree r b K depth H j = true)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ r) (hub : u ≤ (b:ℝ)/100) (hu : (cell H j).ContainsReal u)
    (hK : K = lastActiveTheta u) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  induction depth generalizing H j with
  | zero => exact margin_of_cell hM hc hk hkp hp (clippedCell_sound hK hL hM hub hu) hK
  | succ depth ih =>
    simp only [checkTree, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with h | ⟨hl, hr⟩
    · exact margin_of_cell hM h hk hkp hp (clippedCell_sound hK hL hM hub hu) hK
    · rcases cell_children hH hu with h | h
      · exact ih (by omega) hl h
      · exact ih (by omega) hr h

private theorem symmetric_margin {r H b Kmax depth p k : ℕ} {u : ℝ}
    (hH : 0 < H) (hM : Kmax ≤ 12) (hcert : check r H b Kmax depth = true)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ r)
    (hu : 0 < u) (hub : u ≤ (b:ℝ)/100)
    (hK₀ : 3 ≤ lastActiveTheta u) (hK₁ : lastActiveTheta u ≤ Kmax) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  let K := lastActiveTheta u
  let j := ⌊(H:ℝ)*u⌋₊
  have hK' : K ∈ List.range' 3 (Kmax-2) := by rw [List.mem_range'_1]; omega
  have hj := gridCells_cover (H := H) hub hK₀ (hK₁.trans hM)
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hcert K hK') j hj
  exact margin_of_tree hH hK₀ (hK₁.trans hM) hc hk hkp hp hub (cell_sound hH hu.le) rfl

theorem signs_of_checked_grid {r H Kmax depth : ℕ} (hlo : 9 ≤ r) (hhi : r ≤ 32)
    (hH : 0 < H) (hM : Kmax ≤ 12)
    (hK : checkScalarCutoffIndex (smallRankFiniteSliceCutoff r).cutoffHundredths Kmax = true)
    (hc : check r H (smallRankFiniteSliceCutoff r).cutoffHundredths Kmax depth = true) :
    signRegularWronskians (2*r) r := by
  have hbound := (scalarCutoffIndex_bounds hK).2
  have hactive (u : ℝ) (hub : u ≤ (smallRankFiniteSliceCutoff r).cutoff) :
      lastActiveTheta u ≤ Kmax :=
    lastActiveTheta_le_cutoff_index hub hbound
  apply signRegularWronskians_two_mul_of_smallRank_centralCells hlo hhi
  · intro p k hk hkp hp hL u hu hub hKn
    exact shiftedMomentWronskian_pos_at_knots_of_symmetric_margin hL (by omega) hu
      (symmetric_margin hH hM hc hk hkp hp hu hub hKn (hactive u hub))
  · intro p k hk hkp hp u hu hub hKn hne
    exact shiftedMomentWronskian_pos_of_symmetric_margin (by omega) hu hne
      (symmetric_margin hH hM hc hk hkp hp hu hub hKn (hactive u hub))

end SmallRankCentralGrid

end Nuttall
