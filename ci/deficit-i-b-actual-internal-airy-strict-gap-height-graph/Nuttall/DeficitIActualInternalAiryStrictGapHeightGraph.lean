import Nuttall.DeficitIActualInternalAiryCriticalEndpointHeights
import Nuttall.DeficitIStrictHeightOnCriticalGap
import Nuttall.DeficitICauchyPhysicalMonotoneHeightGraph
import Nuttall.DeficitICauchyPhysicalHeightGraphStrictJets
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar
noncomputable section

set_option maxHeartbeats 2600000 in
/-- Actual clipped real-axis or oblique Airy interface on a strict
parameter gap becomes a continuous physical height graph, with
ordinary first and second jets on every strictly trimmed height.
No inverse derivative is asserted at the original critical endpoints.
The input nonstationarity is exactly the one supplied by avoiding the
actual critical parameter marks, not an independent chart bound. -/
theorem actual_internalAiry_strict_gap_height_graph_jets
    (E : CauchyLensEndpointAssemblyData) (Q : Scales)
    {L : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip L Q.R Q.S dlo dhi Q.K)
    (hZ : E.chart.Z=D.Z) (hRadius : E.chart.R=Q.S)
    (hCut : Q.C₁*E.ρ<Q.S)
    (j : Bool⊕Bool) {a b : ℝ} (h0 : 0≤a) (hab : a<b) (hb : b≤Q.C₁*E.ρ) :
    let v := actualInternalAiryDirection j
    let γ : ℝ→ℂ := fun t => D.Z (v*(t:ℂ))
    let φ : ℝ→ℝ := fun t => (γ t).im
    let T := uIcc (φ a) (φ b)
    (∀ t∈Ioo a b, deriv φ t≠0) →
    ∃ inv : ℝ→ℝ,
      ContinuousOn inv T ∧
      (∀ y∈T, inv y∈Icc a b ∧ φ (inv y)=y) ∧
      (∀ t∈Icc a b, φ t∈T ∧ inv (φ t)=t) ∧
      (γ '' Icc a b = {z : ℂ | z.im∈T ∧ z.re=(γ (inv z.im)).re}) ∧
      let x : ℝ→ℝ := fun y => (γ (inv y)).re
      let x₁ : ℝ→ℝ := fun y => (deriv γ (inv y)).re/(deriv γ (inv y)).im
      ∀ y∈Ioo (min (φ a) (φ b)) (max (φ a) (φ b)),
        HasDerivAt inv ((deriv γ (inv y)).im)⁻¹ y ∧ HasDerivAt x (x₁ y) y ∧
        HasDerivAt x₁
          (((deriv (deriv γ) (inv y)).re*(deriv γ (inv y)).im -
            (deriv γ (inv y)).re*(deriv (deriv γ) (inv y)).im)/
            ((deriv γ (inv y)).im)^3) y := by
  intro v γ φ T hNo
  let U := Ioo (-Q.S) Q.S
  let ψ : ℝ→ℂ := fun t => v*(t:ℂ)
  have hv : ‖v‖=1 := by
    cases j with
    | inl k => cases k <;> simp [v,actualInternalAiryDirection]
    | inr k => exact cauchyAiryLensDirection_unit k
  have hS : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hJ : Icc a b ⊆ U := fun _ ht =>
    ⟨(neg_lt_zero.mpr hS).trans_le (h0.trans ht.1),ht.2.trans_lt (hb.trans_lt hCut)⟩
  have hOpen (t : ℝ) (ht : t∈U) : ψ t∈ball (0:ℂ) E.chart.R := by
    change v*(t:ℂ)∈ball (0:ℂ) E.chart.R
    rw [mem_ball,dist_zero_right,Complex.norm_mul,hv,one_mul,Complex.norm_real,Real.norm_eq_abs,hRadius]
    exact abs_lt.mpr ht
  have hZdiff : DifferentiableOn ℂ E.chart.Z (ball (0:ℂ) E.chart.R) :=
    fun z hz => (E.chart.deriv z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
  have hZA : AnalyticOnNhd ℂ E.chart.Z (ball (0:ℂ) E.chart.R) :=
    hZdiff.analyticOnNhd isOpen_ball
  have hA : AnalyticOnNhd ℝ γ U := by
    intro t ht
    have hLin : AnalyticAt ℝ ψ t := analyticAt_const.mul (Complex.ofRealCLM.analyticAt t)
    have hp : AnalyticAt ℂ E.chart.Z (ψ t) := hZA _ (hOpen t ht)
    have hcomp : AnalyticAt ℝ (E.chart.Z ∘ ψ) t := hp.restrictScalars.comp hLin
    simpa only [Function.comp_def,hZ] using hcomp
  have hγ (t : ℝ) (ht : t∈U) : HasDerivAt γ (deriv γ t) t :=
    (hA t ht).differentiableAt.hasDerivAt
  have hDγ : AnalyticOnNhd ℝ (deriv γ) U := hA.deriv
  have hγ₁ (t : ℝ) (ht : t∈U) : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    (hDγ t ht).differentiableAt.hasDerivAt
  have hφ (t : ℝ) (ht : t∈U) : HasDerivAt φ ((deriv γ t).im) t := by
    have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    simpa only [Function.comp_def,Complex.imCLM_apply] using hh
  have hC : ContinuousOn γ (Icc a b) :=
    fun t ht => (hγ t (hJ ht)).continuousAt.continuousWithinAt
  have hF : ContinuousOn φ (Icc a b) :=
    fun t ht => (hφ t (hJ ht)).continuousAt.continuousWithinAt
  have hContDeriv : ContinuousOn (deriv φ) (Ioo a b) := by
    have hEq : EqOn (deriv φ) (fun t => (deriv γ t).im) (Ioo a b) :=
      fun t ht => (hφ t (hJ (Ioo_subset_Icc_self ht))).deriv
    have hC' : ContinuousOn (fun t => (deriv γ t).im) (Ioo a b) :=
      fun t ht => Complex.continuous_im.continuousAt.comp
        ((hγ₁ t (hJ (Ioo_subset_Icc_self ht))).continuousAt) |>.continuousWithinAt
    exact hC'.congr hEq
  obtain ⟨inv,hInv,hR,hBack,hImage⟩ := physical_monotone_height_piece_graph hab.le hC
    (strict_height_on_each_critical_gap hF hContDeriv hNo)
  refine ⟨inv,hInv,hR,hBack,hImage,?_⟩
  intro x x₁ y hy
  have hNZ (t : ℝ) (ht : t∈Ioo a b) : (deriv γ t).im≠0 := by
    rw [←(hφ t (hJ (Ioo_subset_Icc_self ht))).deriv]
    exact hNo t ht
  exact physical_monotone_height_graph_strict_interior_jet hInv hR
    (fun t ht => hγ t (hJ (Ioo_subset_Icc_self ht)))
    (fun t ht => hγ₁ t (hJ (Ioo_subset_Icc_self ht))) hNZ hy

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_internalAiry_strict_gap_height_graph_jets
