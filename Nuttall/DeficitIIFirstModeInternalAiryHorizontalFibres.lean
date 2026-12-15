import Nuttall.DeficitIActualInternalAiryAxisClippedParam
import Nuttall.DeficitIActualNativeObliqueCollarFiniteAnchor
import Nuttall.DeficitICauchyActualInternalAirySectorInterfaces

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar TruncatedDeformation
noncomputable section

/-- At every height, not just between event marks, the four exact
clipped Airy interfaces admit finitely many physical abscissae.
The oblique model rays use the analytic height anchor; the two real
model rays use their signed monotone physical height. -/
theorem actual_internalAiry_horizontal_fibre_finite
    (E : CauchyLensEndpointAssemblyData) (Q : Scales)
    {L F F₁ F₂ : ℂ → ℂ} {dlo dhi σ : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q E.chart.tip F F₁ F₂ D.Z D.Z₁ σ)
    (hZ : E.chart.Z = D.Z) (hRadius : E.chart.R = Q.S)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hCut : Q.C₁*E.ρ < Q.S)
    (hSeed : ∀ k : Bool, ∃ t : ℝ, t ∈ Ioo (-E.chart.R) E.chart.R ∧
      (E.chart.velocity k t).im ≠ 0)
    (y : ℝ) :
    ({x : ℝ | cartPoint x y ∈ d8InternalAirySectorInterfaces D Q.C₁ E.ρ}).Finite := by
  let J := Icc (0:ℝ) (Q.C₁*E.ρ)
  have hAxis (u : ℂ) (hF : (J ∩ (fun t : ℝ => (D.Z (u*(t:ℂ))).im) ⁻¹' ({y}:Set ℝ)).Finite) :
      ({x : ℝ | cartPoint x y ∈ d8InternalAiryUnitAxis D u Q.C₁ E.ρ}).Finite := by
    apply (hF.image (fun t : ℝ => (D.Z (u*(t:ℂ))).re)).subset
    intro x hx
    obtain ⟨⟨t,ht,he⟩,_⟩ := hx
    change D.Z (u*(t:ℂ)) = cartPoint x y at he
    refine ⟨t,⟨ht,?_⟩,?_⟩
    · change (D.Z (u*(t:ℂ))).im ∈ ({y}:Set ℝ)
      rw [he,cartPoint_im]
      exact mem_singleton y
    · simp only [he,cartPoint_re]
  have hJ : J ⊆ Ioo (-E.chart.R) E.chart.R := by
    intro t ht
    have hS : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
    exact ⟨by rw [hRadius]; exact (neg_lt_zero.mpr hS).trans_le ht.1,
      by rw [hRadius]; exact ht.2.trans_lt hCut⟩
  have hO (k : Bool) : ({x : ℝ | cartPoint x y ∈ d8InternalAiryOblique D k Q.C₁ E.ρ}).Finite := by
    rw [d8InternalAiryOblique_eq_unitAxis]
    obtain ⟨t,ht,hn⟩ := hSeed k
    apply hAxis
    have h := actual_oblique_chart_compact_finite_height_pullback_of_anchor E.chart k hJ ht hn (finite_singleton y)
    simpa only [CauchyLensEndpointChart.point,hZ] using h
  have hn : 0 ≤ Q.C₁*E.ρ := mul_nonneg (by linarith only [Q.c₁_pos,hSmall]) E.ρ_pos.le
  have hM := actual_internalAiry_real_axes_signed_height_order C hn hCut.le
  have hP : ({x : ℝ | cartPoint x y ∈ d8InternalAiryUnitAxis D 1 Q.C₁ E.ρ}).Finite := by
    apply hAxis
    apply Set.Subsingleton.finite
    intro s hs t ht
    have hEq : σ*(D.Z (s:ℂ)).im = σ*(D.Z (t:ℂ)).im := by
      have hs' : (D.Z (s:ℂ)).im = y := by simpa using hs.2
      have ht' : (D.Z (t:ℂ)).im = y := by simpa using ht.2
      rw [hs',ht']
    exact hM.1.injOn hs.1 ht.1 hEq
  have hN : ({x : ℝ | cartPoint x y ∈ d8InternalAiryUnitAxis D (-1) Q.C₁ E.ρ}).Finite := by
    apply hAxis
    apply Set.Subsingleton.finite
    intro s hs t ht
    have hEq : σ*(D.Z (-(s:ℂ))).im = σ*(D.Z (-(t:ℂ))).im := by
      have hs' : (D.Z (-(s:ℂ))).im = y := by simpa using hs.2
      have ht' : (D.Z (-(t:ℂ))).im = y := by simpa using ht.2
      rw [hs',ht']
    exact hM.2.injOn hs.1 ht.1 hEq
  exact (hP.union hN).union ((hO false).union (hO true))

end
end Nuttall.DeficitI
