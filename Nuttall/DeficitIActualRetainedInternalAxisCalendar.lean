import Nuttall.DeficitIActualAugmentedCrossFamilyEvents
import Nuttall.DeficitIActualInternalAiryCriticalEndpointHeights

/-! Fixed events and exact clipped radii for the six auxiliary axes
actually retained by the augmented physical height atlas. The negative
inward axis is not duplicated: its carrier is the original K. -/
namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar
noncomputable section
set_option autoImplicit false

private theorem actual_positive_model_axis_height_deriv_ne_zero
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ t : ℝ}
    (D : Chart Q A F F₁ F₂ Z Z₁ σ) (hp : (t:ℂ)∈closedBall (0:ℂ) Q.S) :
    deriv (fun x : ℝ => (Z (x:ℂ)).im) t ≠ 0 := by
  have hL : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hZ : HasDerivAt (fun x : ℝ => Z (x:ℂ)) (Z₁ (t:ℂ)) t := by
    simpa only [Function.comp_def,smul_eq_mul,mul_one,one_mul] using
      ((D.inverse _ hp).1.scomp t hL)
  have hI : HasDerivAt (fun x : ℝ => (Z (x:ℂ)).im) (Z₁ (t:ℂ)).im t := by
    simpa only [Function.comp_def,Complex.imCLM_apply] using
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hZ)
  intro hz
  have hZero : (Z₁ (t:ℂ)).im=0 := hI.deriv.symm.trans hz
  have hV := D.vertical hp
  rw [hZero,mul_zero] at hV
  exact (not_le_of_gt Q.my_pos) hV

set_option maxHeartbeats 2400000 in
theorem exists_actual_retained_internal_axis_calendar
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    {L F F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi σ : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (DC : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (σ tip))
    (hZ : ∀ tip, (E tip).chart.Z=(D tip).Z) (hR : ∀ tip, (E tip).chart.R=Q.S)
    (hdhi : ∀ tip, 0<dhi tip) (hLarge : ∀ tip, 2*dhi tip≤Q.C₁)
    (hCut : ∀ tip, Q.C₁*(E tip).ρ<Q.S)
    (hSeed : ∀ (tip k : Bool), ∃ t : ℝ,
      t∈Ioo (-(E tip).chart.R) (E tip).chart.R ∧ ((E tip).chart.velocity k t).im≠0) :
    ∃ (exit : Bool → Option Bool → ℝ) (H : Set ℝ), H.Finite ∧
    (∀ tip, (E tip).chart.tip.im∈H) ∧
    ∀ tip k,
      let u := actualInternalAiryDirection (actualAuxAiryDirection k)
      let P := fun t : ℝ => (D tip).Z (u*(t:ℂ))
      let g := fun t : ℝ => (P t).im
      let e := exit tip k
      e∈Ioo 0 (Q.C₁*(E tip).ρ) ∧
      d8InternalAiryUnitAxis (D tip) u Q.C₁ (E tip).ρ = P '' Icc 0 e ∧
      g 0∈H ∧ g e∈H ∧ (∀ t∈Icc 0 e, deriv g t=0→g t∈H) := by
  have hOne (tip : Bool) := actual_internalAiry_finite_critical_and_endpoint_heights
    (E tip) Q (D tip) (hZ tip) (hR tip) (hdhi tip) (hLarge tip) (hCut tip) (hSeed tip)
  choose exit H hFin hExit hTip hStat hDeriv using hOne
  let H₀ := H false ∪ H true
  have hU (tip : Bool) : H tip ⊆ H₀ := by
    cases tip
    · exact subset_union_left
    · exact subset_union_right
  refine ⟨fun tip k => exit tip (actualAuxAiryDirection k),H₀,(hFin false).union (hFin true),
    fun tip => hU tip (hTip tip),?_⟩
  intro tip k u P g e
  obtain ⟨hE,hLast,hImage⟩ := hExit tip (actualAuxAiryDirection k)
  have hFirst : g 0=(E tip).chart.tip.im := by
    change ((D tip).Z (u*((0:ℝ):ℂ))).im=_
    rw [Complex.ofReal_zero,mul_zero,(D tip).zero]
  refine ⟨hE,hImage,?_ ,hU tip hLast,?_⟩
  · rw [hFirst]
    exact hU tip (hTip tip)
  · intro t ht hGt
    have hB : (t:ℂ)∈closedBall (0:ℂ) Q.S := by
      rw [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg ht.1]
      exact ht.2.trans ((hE.2.trans (hCut tip)).le)
    cases k with
    | none =>
      have hn := actual_positive_model_axis_height_deriv_ne_zero (DC tip) hB
      apply (hn ?_).elim
      simpa only [g,P,u,actualAuxAiryDirection,actualInternalAiryDirection,Sum.elim_inl,if_true,one_mul]
        using hGt
    | some k =>
      have ht' : t∈Icc 0 (exit tip (Sum.inr k)) := ht
      have hD := hDeriv tip k t ht'
      change HasDerivAt g (((E tip).chart.velocity k t).im) t at hD
      have hI : ((E tip).chart.velocity k t).im=0 := hD.deriv.symm.trans hGt
      have hm := hStat tip k t ht' hI
      apply hU tip
      have hP : P t=(E tip).chart.point k t := by
        change (D tip).Z (cauchyAiryLensDirection k*(t:ℂ)) =
          (E tip).chart.Z (cauchyAiryLensDirection k*(t:ℂ))
        rw [hZ tip]
      change (P t).im∈H tip
      rwa [hP]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_retained_internal_axis_calendar
