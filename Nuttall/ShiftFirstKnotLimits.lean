import Nuttall.ShiftedMomentWronskianReduction
import Nuttall.ShiftCoreNorm
import Nuttall.ShiftFirstKnotSign

namespace Nuttall

open Filter Set
open scoped Topology BigOperators

private theorem thetaKnot_le_of_pos_le {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    thetaKnot m ≤ thetaKnot n := by
  unfold thetaKnot
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)) (by norm_num)

private theorem activeThetaIndices_between_knots {m : ℕ} {u : ℝ}
    (hleft : thetaKnot m < u) (hright : u < thetaKnot (m+1)) :
    activeThetaIndices u = (Finset.range (m+1)).erase 0 := by
  ext n
  simp only [mem_activeThetaIndices, Finset.mem_erase, Finset.mem_range]
  constructor
  · rintro ⟨hn, hu⟩
    have hnm : n < m+1 := by
      by_contra! h
      exact (not_lt_of_ge (thetaKnot_le_of_pos_le (by omega) h)) (hu.trans hright)
    exact ⟨by omega, hnm⟩
  · rintro ⟨hn, hnm⟩
    have hn₀ : 0 < n := by omega
    exact ⟨hn₀, (thetaKnot_le_of_pos_le hn₀ (by omega)).trans_lt hleft⟩

private theorem between_knots_ne_knot {m : ℕ} {u : ℝ}
    (hleft : thetaKnot m < u) (hright : u < thetaKnot (m+1)) :
    ∀ n : ℕ, 0 < n → u ≠ thetaKnot n := by
  intro n hn
  by_cases h : n ≤ m
  · exact ne_of_gt ((thetaKnot_le_of_pos_le hn h).trans_lt hleft)
  · exact ne_of_lt (hright.trans_le (thetaKnot_le_of_pos_le (by omega) (by omega)))

private theorem thetaKnot_one : thetaKnot 1 = 0 := by
  simp [thetaKnot]

private theorem thetaKnot_two_lt_three : thetaKnot 2 < thetaKnot 3 := by
  unfold thetaKnot
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Real.log_lt_log <;> norm_num

private theorem summedCorrectedShiftCore_left_of_firstKnot (M k : ℕ) {u : ℝ}
    (hu : 0 < u) (h : u < thetaKnot 2) :
    summedCorrectedShiftCore M k u = correctedShiftCore M k u 0 := by
  have hs : activeThetaIndices u = {1} := by
    rw [activeThetaIndices_between_knots (m := 1) (by simpa [thetaKnot_one] using hu) h]
    decide
  simp [summedCorrectedShiftCore, hs, thetaKnot_one]

private theorem summedCorrectedShiftCore_right_of_firstKnot (M k : ℕ) {u : ℝ}
    (h₂ : thetaKnot 2 < u) (h₃ : u < thetaKnot 3) :
    summedCorrectedShiftCore M k u =
      correctedShiftCore M k u 0 +
        (Real.sqrt 2)⁻¹ • correctedShiftCore M k u (thetaKnot 2/u) := by
  have hs : activeThetaIndices u = {1,2} := by
    rw [activeThetaIndices_between_knots (m := 2) h₂ h₃]
    decide
  simp [summedCorrectedShiftCore, hs, thetaKnot_one, show (1:ℕ) ≠ 2 by decide]

private theorem continuous_correctedShiftCore_pair (M k : ℕ) :
    Continuous (fun x : ℝ × ℝ => correctedShiftCore M k x.1 x.2) := by
  unfold correctedShiftCore shiftCorrectionMatrix
  fun_prop

private theorem eventually_signed_matrix_limits {k : ℕ}
    (A : ℝ → ℝ → Matrix (Fin k) (Fin k) ℝ)
    (hA : Continuous (fun x : ℝ × ℝ => A x.1 x.2)) {a ε : ℝ} (ha : a ≠ 0)
    (hl : 0 < ε * (A a 0).det)
    (hr : ε * (A a 0 + (Real.sqrt 2)⁻¹ • A a 1).det < 0) :
    ∀ᶠ u in 𝓝 a, 0 < ε * (A u 0).det ∧
      ε * (A u 0 + (Real.sqrt 2)⁻¹ • A u (a/u)).det < 0 := by
  let f (u : ℝ) := ε * (A u 0).det
  let g (u : ℝ) := ε * (A u 0+(Real.sqrt 2)⁻¹ • A u (a/u)).det
  have hfA : Continuous (fun u : ℝ => A u 0) := hA.curry_left
  have hf : Continuous f := hfA.matrix_det.const_mul ε
  have hgArg : ContinuousAt (fun u : ℝ => (u,a/u)) a :=
    continuousAt_id.prodMk (continuousAt_const.div continuousAt_id ha)
  have hgA : ContinuousAt (fun u : ℝ => A u (a/u)) a :=
    ContinuousAt.comp' (f := fun u : ℝ => (u,a/u)) (g := fun x : ℝ × ℝ => A x.1 x.2)
      (x := a) hA.continuousAt hgArg
  have hgMatrix : ContinuousAt (fun u : ℝ => A u 0+(Real.sqrt 2)⁻¹ • A u (a/u)) a :=
    hfA.continuousAt.add (hgA.const_smul ((Real.sqrt 2)⁻¹))
  have hdet : Continuous (fun H : Matrix (Fin k) (Fin k) ℝ => H.det) := continuous_id.matrix_det
  have hgDet : ContinuousAt (fun u : ℝ =>
      (A u 0+(Real.sqrt 2)⁻¹ • A u (a/u)).det) a :=
    ContinuousAt.comp' (f := fun u : ℝ => A u 0+(Real.sqrt 2)⁻¹ • A u (a/u))
      (g := fun H : Matrix (Fin k) (Fin k) ℝ => H.det) (x := a)
      hdet.continuousAt hgMatrix
  have hg : ContinuousAt g a := hgDet.const_mul ε
  have hf₀ : 0 < f a := hl
  have hg₀ : g a < 0 := by
    change ε * (A a 0+(Real.sqrt 2)⁻¹ • A a (a/a)).det < 0
    rw [div_self ha]
    exact hr
  have hfg : ∀ᶠ u in 𝓝 a, 0 < f u ∧ g u < 0 :=
    (hf.continuousAt.eventually (eventually_gt_nhds hf₀)).and
      (hg.eventually (eventually_lt_nhds hg₀))
  exact hfg

set_option maxHeartbeats 2400000 in
/-- The signs of the two finite limiting matrices yield the Wronskian
signs throughout sufficiently small adjacent open intervals. -/
theorem shiftedMomentWronskian_sign_change_of_firstKnot_limits {l : ℕ} (hl : 1 ≤ l)
    (hleft : 0 < (-1:ℝ)^((l+1)*l/2) *
      (correctedShiftCore (2*l-1) (l+1) (thetaKnot 2) 0).det)
    (hright : (-1:ℝ)^((l+1)*l/2) *
      (correctedShiftCore (2*l-1) (l+1) (thetaKnot 2) 0 +
        (Real.sqrt 2)⁻¹ • correctedShiftCore (2*l-1) (l+1) (thetaKnot 2) 1).det < 0) :
    ∃ δ > 0,
      (∀ u ∈ Ioo (thetaKnot 2-δ) (thetaKnot 2), 0 < shiftedMomentWronskian l (l+1) u) ∧
      (∀ u ∈ Ioo (thetaKnot 2) (thetaKnot 2+δ), shiftedMomentWronskian l (l+1) u < 0) := by
  let a := thetaKnot 2
  let b := thetaKnot 3
  let ε := (-1:ℝ)^((l+1)*l/2)
  let A := correctedShiftCore (2*l-1) (l+1)
  let f (u : ℝ) := ε * (A u 0).det
  let g (u : ℝ) := ε * (A u 0+(Real.sqrt 2)⁻¹ • A u (a/u)).det
  have ha : 0 < a := by
    unfold a thetaKnot
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hab : a < b := thetaKnot_two_lt_three
  have hgood : ∀ᶠ u in 𝓝 a, 0 < f u ∧ g u < 0 :=
    eventually_signed_matrix_limits A (continuous_correctedShiftCore_pair (2*l-1) (l+1))
      ha.ne' hleft hright
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hgood
  let δ := min r (min a (b-a))
  have hδ : 0 < δ := lt_min hr (lt_min ha (sub_pos.2 hab))
  have hδr : δ ≤ r := min_le_left _ _
  have hδa : δ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b-a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro u hu
    change a-δ < u ∧ u < a at hu
    have hu₀ : 0 < u := by linarith only [hu.1,hδa]
    have hu₁ : u < a := hu.2
    have hnear : u ∈ Metric.ball a r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith only [hu.1,hu₁,hδr,hr]
    have hpos := (hball u hnear).1
    have hne := between_knots_ne_knot (m := 1)
      (by simpa [thetaKnot_one] using hu₀) hu₁
    have h := (shiftedMomentWronskian_firstKnot_weighted_pos_iff hl hu₀ hne 1).2
    simp only [one_mul] at h
    apply h
    simpa only [f,A,ε,summedCorrectedShiftCore_left_of_firstKnot (2*l-1) (l+1) hu₀ hu₁] using hpos
  · intro u hu
    change a < u ∧ u < a+δ at hu
    have hu₂ : a < u := hu.1
    have hu₃ : u < b := by linarith only [hu.2,hδb]
    have hu₀ := ha.trans hu₂
    have hnear : u ∈ Metric.ball a r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith only [hu.2,hu₂,hδr,hr]
    have hneg := (hball u hnear).2
    have hne := between_knots_ne_knot (m := 2) hu₂ hu₃
    have h := (shiftedMomentWronskian_firstKnot_weighted_pos_iff hl hu₀ hne (-1)).2
    have hneg' := neg_pos.mpr hneg
    simp only [g, A, a, ε, summedCorrectedShiftCore_right_of_firstKnot (2*l-1) (l+1) hu₂ hu₃,
      neg_mul, one_mul] at hneg' h
    exact neg_pos.mp (h hneg')

/-- Theorem 6.3 of the preprint. The ordinary shifted-moment Wronskian
has opposite strict signs on the two open intervals adjoining the first knot. -/
theorem shiftedMomentWronskian_firstKnot_sign_change {r : ℕ} (hr : 3 ≤ r) (ho : Odd r) :
    ∃ δ > 0,
      (∀ u ∈ Ioo (thetaKnot 2-δ) (thetaKnot 2), 0 < shiftedMomentWronskian (r-1) r u) ∧
      (∀ u ∈ Ioo (thetaKnot 2) (thetaKnot 2+δ), shiftedMomentWronskian (r-1) r u < 0) := by
  have hl : 2 ≤ r-1 := by omega
  have he : Even (r-1) := by
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff]
    omega
  simpa only [Nat.sub_add_cancel (show 1 ≤ r by omega)] using
    shiftedMomentWronskian_sign_change_of_firstKnot_limits (show 1 ≤ r-1 by omega)
      (firstKnot_left_limit_pos hl) (firstKnot_right_limit_neg hl he)

#print axioms shiftedMomentWronskian_sign_change_of_firstKnot_limits
#print axioms shiftedMomentWronskian_firstKnot_sign_change

end Nuttall
