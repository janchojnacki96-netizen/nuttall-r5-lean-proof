import Nuttall.DeficitICauchyPhysicalTipMovingHorizontalExcision
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation
open scoped Topology Matrix Interval
noncomputable section

/-- The unit-speed physical tip half-line still meets the actual
original Mellin source in at most one point at each moving height. -/
theorem physical_tip_halfline_ae_off_original_source
    (a b η : ℝ) (χ : ℝ→ℝ) (upper right : Bool) :
    let A := cartPoint a (if upper then b else -b)
    let point := fun s : ℝ => A+(if right then (s:ℂ) else -(s:ℂ))+(η:ℂ)*I
    ∀ᵐ s : ℝ ∂(volume : Measure ℝ), point s∉range (physicalMomentPoint a b χ) := by
  intro A point
  let y := (if upper then b else -b)+η
  let p := physicalMomentPoint a b χ
  have hp (t : ℝ) : (p t).im=t := by
    unfold p physicalMomentPoint
    split <;> exact cartPoint_im _ _
  have hBad : ({s : ℝ | point s∈range p}).Finite := by
    apply (finite_singleton (if right then (p y).re-a else a-(p y).re)).subset
    intro s hs
    obtain ⟨t,ht⟩ := hs
    have him := congrArg Complex.im ht
    rw [hp t] at him
    have ht' : t=y := by
      cases right <;> simpa [point,A,y,cartPoint_im,Complex.add_im,Complex.mul_im] using him
    subst t
    have hre := congrArg Complex.re ht
    apply mem_singleton_iff.mpr
    cases right <;> simp [point,A,cartPoint_re,Complex.add_re,Complex.mul_re] at hre ⊢ <;>
      linarith only [hre]
  rw [ae_iff]
  simp only [not_not]
  change volume ({s : ℝ | point s∈range p})=0
  exact hBad.measure_zero (volume : Measure ℝ)

set_option maxHeartbeats 900000 in
/-- The same literal stopped H has vanishing moving halfcap flux at
either tip. The half-power cap is required only OFF the actual Mellin
source; deleting its one-point horizontal section changes no integral.
No boundary representative of H on the original source is required. -/
theorem actual_stopped_H_tip_offsource_halfcap_flux_tendsto_zero
    {ι : Type*} {l : Filter ι}
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (coef : Fin p→ℂ) (ell : ℂ)
    (upper right : Bool) (j : Fin 2)
    {w : ℂ} {η r : ι→ℝ} {C : ℝ}
    (hw : cartPoint a (if upper then b else -b)≠w)
    (hη : Tendsto η l (𝓝 0)) (hr : Tendsto r l (𝓝 0))
    (hR : ∀ᶠ i in l, 0≤r i) (hC : 0≤C) :
    let A := cartPoint a (if upper then b else -b)
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell z).ofLp j
    let point := fun i (s : ℝ) => A+(if right then (s:ℂ) else -(s:ℂ))+(η i:ℂ)*I
    let g := fun i s => H (point i s)/(point i s-w)
    (∀ᶠ i in l, IntervalIntegrable (g i) volume 0 (r i)) →
    (∀ᶠ i in l, ∀ s∈Ioo 0 (r i), point i s∉range (physicalMomentPoint a b χ) →
      ‖H (point i s)‖≤C*‖point i s-A‖^(-(1/2):ℝ)) →
    Tendsto (fun i => ∫ s in 0..r i, g i s) l (𝓝 0) := by
  classical
  intro A H point g hInt hPhys
  let H₀ : ℂ→ℂ := fun z => if z∈range (physicalMomentPoint a b χ) then 0 else H z
  let g₀ := fun i s => H₀ (point i s)/(point i s-w)
  have hAE (i : ι) : g i =ᵐ[(volume : Measure ℝ)] g₀ i := by
    filter_upwards [physical_tip_halfline_ae_off_original_source a b (η i) χ upper right] with s hs
    change point i s∉range (physicalMomentPoint a b χ) at hs
    simp only [g,g₀,H₀,if_neg hs]
  have hI₀ : ∀ᶠ i in l, IntervalIntegrable (g₀ i) volume 0 (r i) :=
    hInt.mono fun i hi => hi.congr_ae ((hAE i).filter_mono ae_restrict_le)
  have hP₀ : ∀ᶠ i in l, ∀ s∈Ioo 0 (r i), ‖H₀ (point i s)‖≤C*‖point i s-A‖^(-(1/2):ℝ) := by
    filter_upwards [hPhys] with i hi
    intro s hs
    by_cases h : point i s∈range (physicalMomentPoint a b χ)
    · simpa only [H₀,if_pos h,norm_zero] using
        mul_nonneg hC (Real.rpow_nonneg (norm_nonneg (point i s-A)) (-(1/2):ℝ))
    · simpa only [H₀,if_neg h] using hi s hs h
  have hT := physical_tip_horizontal_halfcap_weighted_flux_tendsto_zero
    (H:=fun _ => H₀) upper right hw hη hr hR hC hI₀ hP₀
  change Tendsto (fun i => ∫ s in 0..r i, g₀ i s) l (𝓝 0) at hT
  refine hT.congr' (Eventually.of_forall fun i => ?_)
  exact (intervalIntegral.integral_congr_ae ((hAE i).mono fun s hs _ => hs)).symm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_tip_halfline_ae_off_original_source
#print axioms Nuttall.DeficitI.actual_stopped_H_tip_offsource_halfcap_flux_tendsto_zero
