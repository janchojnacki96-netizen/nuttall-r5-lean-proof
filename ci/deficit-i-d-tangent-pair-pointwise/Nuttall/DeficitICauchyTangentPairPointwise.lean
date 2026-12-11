import Nuttall.DeficitICauchyArcGeometry
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.Abel

/-!
Pointwise whole-arc error from simultaneous small turning and
Lipschitz tangent bounds. There is no shortness condition on the
length and no new singular operator.
-/

namespace Nuttall.DeficitI

open Complex Set
open scoped Interval

theorem d8ArcChord_bound_of_tangent_pair
    {γ v : ℝ → ℂ} {Λ L s t : ℝ} (hΛ : 0 ≤ Λ)
    (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L)
    (hγ : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x)
    (hv : ∀ p ∈ Icc 0 L, ∀ q ∈ Icc 0 L,
      ‖v q-v p‖ ≤ min (1/2) (Λ*|q-p|)) :
    ‖γ t-γ s-((t-s : ℝ) : ℂ)*v s‖ ≤ min (|t-s|/2) (Λ*(t-s)^2) := by
  let F : ℝ → ℂ := fun x => γ x - x • v s
  have hseg : uIcc s t ⊆ Icc 0 L := uIcc_subset_Icc hs ht
  have hD (x : ℝ) (hx : x ∈ uIcc s t) :
      HasDerivWithinAt F (v x-v s) (uIcc s t) x := by
    have hb : HasDerivAt (fun y : ℝ => y • v s) (v s) x := by
      simpa only [one_smul] using (hasDerivAt_id' x).smul_const (v s)
    exact ((hγ x (hseg hx)).sub hb).hasDerivWithinAt
  have hLip (x : ℝ) (hx : x ∈ uIcc s t) :
      ‖v x-v s‖ ≤ min (1/2) (Λ*|t-s|) :=
    (hv s hs x (hseg hx)).trans
      (min_le_min le_rfl (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) hΛ))
  have hMV := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hD hLip
    left_mem_uIcc right_mem_uIcc
  have hsimp : F t-F s = γ t-γ s-(t-s) • v s := by
    simp only [F, sub_smul]
    abel
  rw [hsimp, Complex.real_smul, Real.norm_eq_abs] at hMV
  refine le_min (hMV.trans ?_) (hMV.trans ?_)
  · calc
      _ ≤ (1/2:ℝ)*|t-s| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      _ = _ := by ring
  · calc
      _ ≤ (Λ*|t-s|)*|t-s| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ = _ := by rw [mul_assoc, ← pow_two, sq_abs]

/-- On the whole physical arc, the regular remainder obeys the old
normal-error profile at an explicit cap k=2Λ. No bound kL≤1 is used. -/
theorem d8ArcPhysicalError_bounds_of_tangent_pair
    {γ v : ℝ → ℂ} {Λ L s t : ℝ} (hΛ : 0 ≤ Λ)
    (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hst : t ≠ s)
    (hγ : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x)
    (hunit : ∀ x ∈ Icc 0 L, ‖v x‖ = 1)
    (hv : ∀ p ∈ Icc 0 L, ∀ q ∈ Icc 0 L,
      ‖v q-v p‖ ≤ min (1/2) (Λ*|q-p|))
    (h : ℝ) :
    let k := 2*Λ
    γ t-γ s-(h:ℂ)*Complex.I*v s ≠ 0 ∧ γ t-γ s ≠ 0 ∧
    ‖cauchyArcPhysicalError γ v s t h‖ ≤ 3*k ∧
    ‖cauchyArcPhysicalError γ v s t h-cauchyArcPhysicalError γ v s t 0‖ ≤
      7*k*|h|/‖cauchyArcNormalZ (t-s) h‖ := by
  intro k
  let k₀ := min k |t-s|⁻¹
  have hu : t-s ≠ 0 := sub_ne_zero.mpr hst
  have hU : 0 < |t-s| := abs_pos.mpr hu
  have hK : 0 ≤ k := by dsimp [k]; positivity
  have hk₀ : 0 ≤ k₀ := le_min hK (inv_nonneg.mpr hU.le)
  have hk : k₀ ≤ k := min_le_left _ _
  have hshort : k₀*|t-s| ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right k |t-s|⁻¹) hU.le).trans_eq
      (inv_mul_cancel₀ hU.ne')
  have ha : ‖cauchyArcTangentError v s t‖ ≤ k₀*|t-s| := by
    rw [cauchyArcTangentError, Complex.norm_div, hunit s hs, div_one]
    have hEq : k₀*|t-s| = min (k*|t-s|) 1 := by
      dsimp only [k₀]
      rw [min_mul_of_nonneg _ _ hU.le, inv_mul_cancel₀ hU.ne']
    rw [hEq, min_comm]
    refine (hv s hs t ht).trans (min_le_min (by norm_num) ?_)
    change Λ * |t-s| ≤ (2 * Λ) * |t-s|
    nlinarith only [mul_nonneg hΛ hU.le]
  have hr : ‖cauchyArcChordError γ v s t‖ ≤ k₀*(t-s)^2/2 := by
    rw [cauchyArcChordError, Complex.norm_div, hunit s hs, div_one]
    have hc := d8ArcChord_bound_of_tangent_pair hΛ hs ht hγ hv
    have hEq : |t-s|⁻¹*(t-s)^2/2 = |t-s|/2 := by
      rw [← sq_abs (t-s)]
      field_simp [hU.ne'] <;> ring
    refine (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2 ?_
    dsimp only [k₀]
    rw [min_mul_of_nonneg _ _ (sq_nonneg (t-s))]
    refine le_min ?_ ?_
    · have h1 : ‖γ t-γ s-((t-s : ℝ) : ℂ)*v s‖ ≤ Λ*(t-s)^2 := hc.trans (min_le_right _ _)
      dsimp only [k]
      nlinarith only [h1]
    · apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).1
      rw [hEq]
      exact hc.trans (min_le_left _ _)
  obtain ⟨hz, hzr, hwr, _, hB, hDiff⟩ :=
    cauchyArcError_normal_bounds (h := h) hk₀ hu ha hr hshort
  have hzero : cauchyArcNormalZ (t-s) 0 = ((t-s : ℝ) : ℂ) := by simp [cauchyArcNormalZ]
  have hz0 : cauchyArcNormalZ (t-s) 0 ≠ 0 := by rw [hzero]; exact Complex.ofReal_ne_zero.mpr hu
  have hzr0 : cauchyArcNormalZ (t-s) 0 + cauchyArcChordError γ v s t ≠ 0 := by
    rw [hzero]
    exact hwr
  have hv0 : v s ≠ 0 := norm_pos_iff.mp (by rw [hunit s hs]; exact zero_lt_one)
  obtain ⟨hd,hE⟩ := cauchyArcPhysicalError_eq (γ := γ) (v := v) hv0 hz hzr
  obtain ⟨hd0,hE0⟩ := cauchyArcPhysicalError_eq (γ := γ) (v := v) hv0 hz0 hzr0
  refine ⟨hd, by simpa using hd0, ?_, ?_⟩
  · rw [hE]
    exact hB.trans (mul_le_mul_of_nonneg_left hk (by norm_num))
  · rw [hE,hE0,hzero]
    exact hDiff.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) (abs_nonneg h))
      (norm_nonneg _))

end Nuttall.DeficitI
