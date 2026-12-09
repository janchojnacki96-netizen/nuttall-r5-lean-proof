import Nuttall.LimitTwoTodaCentralNodeCurvature
import Nuttall.LimitTwoTodaInverseMomentReal

/-! The real inverse-square bound for the actual central node
density, not merely the shifted unnormalized reference measure. -/
namespace Nuttall.LimitTwo

open MeasureTheory Set Filter
open scoped BigOperators

theorem todaCentralNodeDensity_zero_of_below {p n : ℕ} {s : Fin p → ℝ} {t : ℝ}
    (hn : 0 < n) (h : ∃ i, s i ≤ t) : todaCentralNodeDensity s n t = 0 := by
  obtain ⟨i,hi⟩ := h
  unfold todaCentralNodeDensity todaShiftedGammaWeight
  simp only [add_zero]
  have H : (∏ j : Fin p, max 0 (s j-t)^n)=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [max_eq_left (sub_nonpos.mpr hi),zero_pow hn.ne']
  rw [H,mul_zero,zero_mul]

/-- The fixed-node central mass has exactly the same normalization in
the inverse-square numerator and denominator. The bound applies to the
actual density with its moving lower faces. -/
theorem todaCentral_inverseSquare_le {p n : ℕ} (hn : 2 ≤ n) (hp : p ≤ 2*n)
    {q B t : ℝ} (ht : 0 ≤ t) (hq : 1 < q)
    (h4 : (Real.pi*Real.exp (4*t))*Real.exp 4 ≤ q)
    (h8 : 8*(Real.pi*Real.exp (4*t)) ≤ q) (hXX : (Real.pi*Real.exp (4*t))^2 ≤ q)
    (ha : q/2 ≤ (n:ℝ))
    (hB : 2*(Real.log (q/(Real.pi*Real.exp (4*t)))/4)/3 ≤ B-t)
    (hcut : B-t ≤ ((n+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (hhalf : 3*(B-t)/((n:ℝ)+1) ≤ 1/2) :
    let C := Icc (fun _ : Fin (p+1) => (0:ℝ)) (fun _ => B)
    let f := fun s : Fin (p+1) → ℝ =>
      (∑ i : Fin (p+1), (s i-t)^(-2:ℤ))*todaCentralNodeDensity s n t
    IntegrableOn f C ∧ (∫ s in C, f s) ≤
      ((p:ℝ)+1)*(inverseMomentBound 2 q).toReal*todaCentralMass (p+1) n B t := by
  intro C f
  let D := Icc (fun _ : Fin (p+1) => t) (fun _ => B)
  let U := Icc (fun _ : Fin (p+1) => (0:ℝ)) (fun _ => B-t)
  let e := MeasurableEquiv.addRight (fun _ : Fin (p+1) => t)
  let X := Real.pi*Real.exp (4*t)
  let S := todaCentralScale (p+1) n t
  let w := fun u : Fin (p+1) → ℝ => (∑ i : Fin (p+1), (u i)^(-2:ℤ))*inverseMomentCubeDensity X n u
  have hS : 0 ≤ S := by unfold S todaCentralScale; positivity
  have he : MeasurePreserving e volume volume := ⟨e.measurable,map_add_right_eq_self volume _⟩
  have hpre : e ⁻¹' D = U := by
    ext u
    change (∀ i, t ≤ u i+t) ∧ (∀ i, u i+t ≤ B) ↔ (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ B-t)
    constructor <;> intro H <;> exact ⟨fun i => by linarith [H.1 i],fun i => by linarith [H.2 i]⟩
  have htr := he.restrict_preimage (s := D) measurableSet_Icc
  rw [hpre] at htr
  have hDC : D ⊆ C := fun _ h => ⟨fun i => ht.trans (h.1 i),h.2⟩
  have hWzero (s : Fin (p+1) → ℝ) (hs : s ∈ C ∧ s ∉ D) : f s = 0 := by
    have H : ∃ i, s i < t := by
      by_contra! h
      exact hs.2 ⟨h,hs.1.2⟩
    obtain ⟨i,hi⟩ := H
    dsimp only [f]
    rw [todaCentralNodeDensity_zero_of_below (by omega : 0 < n) ⟨i,hi.le⟩,mul_zero]
  have hRef := inverseMoment_cube_invSquare_real hn hp (show 0 < X by unfold X; positivity)
    hq h4 h8 hXX ha hB hcut hhalf
  have Eμ : Measure.pi (fun _ : Fin (p+1) => (volume : Measure ℝ).restrict (Icc 0 (B-t))) =
      volume.restrict U := by
    rw [← Measure.restrict_pi_pi (μ := fun _ : Fin (p+1) => (volume : Measure ℝ))]
    congr 1
    ext u
    simp only [U,Set.mem_pi,Set.mem_Icc,Set.mem_univ,forall_true_left,Pi.le_def]
    exact forall_and
  rw [Eμ] at hRef
  have H (u : Fin (p+1) → ℝ) (hu : u ∈ U) : f (e u) = S*w u := by
    change (∑ i : Fin (p+1), (u i+t-t)^(-2:ℤ))*todaCentralNodeDensity (fun i => u i+t) n t = _
    rw [← todaCentralNodeDensity_eq_nested, todaDensity_integrate_gamma_shift u hu.1]
    unfold S w X
    simp only [add_sub_cancel_right]
    ring
  have hInt : IntegrableOn f D := by
    apply (htr.integrable_comp_emb e.measurableEmbedding).mp
    exact (hRef.1.const_mul S).congr ((ae_restrict_mem measurableSet_Icc).mono fun u hu => (H u hu).symm)
  constructor
  · apply ((hInt.integrable_indicator measurableSet_Icc).restrict).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    by_cases hh : s ∈ D
    · rw [indicator_of_mem hh]
    · rw [indicator_of_notMem hh,hWzero s ⟨hs,hh⟩]
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hDC hWzero,
      ← htr.integral_comp' f, todaCentralMass_eq (by omega : 0 < n) ht]
    have E : (∫ u in U, f (e u)) = S*(∫ u in U, w u) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc H
    rw [E]
    calc
      _ ≤ S*(((p:ℝ)+1)*(inverseMomentBound 2 q).toReal*
          (∫ u in U, inverseMomentCubeDensity X n u)) := mul_le_mul_of_nonneg_left hRef.2 hS
      _ = _ := by unfold S X U; ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.todaCentral_inverseSquare_le
