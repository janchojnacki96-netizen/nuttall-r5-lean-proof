import Nuttall.DeficitIActualNativeObliqueCollarFiniteAnchor
import Nuttall.DeficitICauchyActualInternalAirySectorInterfaces
import Nuttall.DeficitILensCommonCollar

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensPhysicalOrientation TruncatedDeformation
noncomputable section

/-- Full horizontal section of the four actual clipped internal Airy
interface curves, not their intersection with a native source. Uses
the analytic oblique seed on the same entire compact parameter interval
and the strict signed chart height order on the real axes. -/
theorem actual_internalAirySectorInterfaces_horizontal_finite
    (E : CauchyLensEndpointAssemblyData) (Q : Scales)
    {L F F₁ F₂ : ℂ → ℂ} {σ dlo dhi ρ y : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q E.chart.tip F F₁ F₂ D.Z D.Z₁ σ)
    (hZ : E.chart.Z = D.Z) (hRadius : E.chart.R = Q.S)
    (hCut : Q.C₁*ρ < Q.S)
    (hSeed : ∀ k : Bool, ∃ r : ℝ, r ∈ Ioo (-E.chart.R) E.chart.R ∧
        (E.chart.velocity k r).im ≠ 0) :
    {x : ℝ | cartPoint x y ∈ d8InternalAirySectorInterfaces D Q.C₁ ρ}.Finite := by
  have hQ : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hModel (u : ℂ) (hu : ‖u‖ = 1) {t : ℝ} (ht : t∈Icc 0 (Q.C₁*ρ)) :
      u*(t:ℂ)∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_mul,hu,one_mul,
      Complex.norm_of_nonneg ht.1]
    exact ht.2.trans hCut.le
  have hAxis (u : ℂ) (hu : ‖u‖ = 1) (hi : u.im = 0) :
      {x : ℝ | cartPoint x y ∈ d8InternalAiryUnitAxis D u Q.C₁ ρ}.Finite := by
    apply Set.Subsingleton.finite
    intro x hx v hv
    obtain ⟨⟨s,hs,he⟩,_⟩ := hx
    obtain ⟨⟨t,ht,hf⟩,_⟩ := hv
    have him : (u*(s:ℂ)).im = (u*(t:ℂ)).im := by simp [Complex.mul_im,hi]
    have hh : (D.Z (u*(s:ℂ))).im = (D.Z (u*(t:ℂ))).im := by
      change D.Z (u*(s:ℂ)) = cartPoint x y at he
      change D.Z (u*(t:ℂ)) = cartPoint v y at hf
      rw [he,hf,cartPoint_im,cartPoint_im]
    have hpt := C.model_line_height_injective (hModel u hu hs) (hModel u hu ht) him hh
    change D.Z (u*(s:ℂ)) = cartPoint x y at he
    change D.Z (u*(t:ℂ)) = cartPoint v y at hf
    have h := congrArg Complex.re (he.symm.trans ((congrArg D.Z hpt).trans hf))
    simpa only [cartPoint_re] using h
  have hOb (k : Bool) : {x : ℝ | cartPoint x y ∈ d8InternalAiryOblique D k Q.C₁ ρ}.Finite := by
    obtain ⟨r,hr,hv⟩ := hSeed k
    let J := Icc (0:ℝ) (Q.C₁*ρ)
    let H := fun t : ℝ => (E.chart.point k t).im
    have hJU : J ⊆ Ioo (-E.chart.R) E.chart.R := by
      intro t ht
      rw [hRadius]
      exact ⟨(neg_lt_zero.mpr hQ).trans_le ht.1,ht.2.trans_lt hCut⟩
    have hFin : (J ∩ H ⁻¹' {y}).Finite :=
      actual_oblique_chart_compact_finite_height_pullback_of_anchor E.chart k hJU hr hv (finite_singleton y)
    rw [d8InternalAiryOblique_eq_unitAxis]
    refine (hFin.image (fun t : ℝ => (E.chart.point k t).re)).subset ?_
    intro x hx
    obtain ⟨⟨t,ht,he⟩,_⟩ := hx
    have hp : E.chart.point k t = cartPoint x y := by
      change E.chart.Z (cauchyAiryLensDirection k*(t:ℂ)) = cartPoint x y
      rw [hZ]
      exact he
    exact ⟨t,⟨ht,by change H t = y; simp only [H,hp,cartPoint_im]⟩,
      by simp only [hp,cartPoint_re]⟩
  have h1 := hAxis (1:ℂ) (by simp) (by simp)
  have h2 := hAxis (-1:ℂ) (by simp) (by simp)
  apply ((h1.union h2).union ((hOb false).union (hOb true))).subset
  intro x hx
  simpa only [d8InternalAirySectorInterfaces,d8InternalAiryRealAxes,Set.mem_union,Set.mem_setOf_eq] using hx

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_internalAirySectorInterfaces_horizontal_finite
