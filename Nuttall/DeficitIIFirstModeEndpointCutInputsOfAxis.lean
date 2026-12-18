import Nuttall.DeficitIIFirstModeEndpointModelCutClearance
import Nuttall.DeficitIIFirstModeSignedBanksOldCutClearance

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI CurvedRoot LensCommonCollar LensHorizontalOverlap
open PhysicalPhaseAdapter PhaseGraphSlope RightStripBoundary LensActualEndpointSupport
noncomputable section

/-- The same negative-axis incidence used for the endpoint circles
already gives the exact splice anchor, on any real subinterval
of the inverse disk. -/
theorem firstMode_old_cut_splice_anchor_of_axis
    {b s t₀ t₁ : ℝ} (Z : ℂ → ℂ) (χ : ℝ → ℝ)
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ s)
    (hK : ∀ t∈Icc 0 s, Z (-(t:ℂ))∈curvedCut b χ) :
    ∀ t∈Icc t₀ t₁, graphPoint χ (Z (-(t:ℂ))).im = Z (-(t:ℂ)) := by
  intro t ht
  have H := hK t ⟨ht₀.trans ht.1,ht.2.trans ht₁⟩
  change (Z (-(t:ℂ))).im ∈ Icc (-b) b ∧ (Z (-(t:ℂ))).re=χ (Z (-(t:ℂ))).im at H
  apply Complex.ext
  · simpa [graphPoint,Complex.mul_re] using H.2.symm
  · simp [graphPoint,Complex.mul_im]

/-- At the endpoint model the same physical incidence supplies the
collar identification, and the same inverse supplies the chart equation.
This leaves the quantitative radius-to-depth budget as a separate task. -/
theorem firstMode_endpoint_model_disjoint_old_cut_of_axis
    {b σ r s dlo dhi K T mx my V Acc depth : ℝ}
    {ρ c₁ C₁ rExit rEnd : ℝ} {A : ℂ} {L : ℂ→ℂ} {χ : ℝ→ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    (G : PhysicalInwardGraphCertificate
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      A σ T mx my V Acc)
    (upper : Bool) (hσ : σ=1 ∨ σ= -1) (hAIm : A.im=σ*b)
    (hs : 0<s) (hden : 0<(8/9:ℝ)*dlo)
    (hDepthG : depth ≤ my*(T/2)) (hDepthV : rEnd/((8/9:ℝ)*dlo) ≤ depth)
    (hT : T/2 ≤ s) (hK : ∀ t∈Icc 0 s, D.Z (-(t:ℂ))∈curvedCut b χ)
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hsmall : 2*c₁ ≤ C₁)
    (hExit₀ : 0<rExit) (hExit : rExit ≤ C₁*ρ) (hEnd : 2*(C₁*ρ) ≤ rEnd)
    (hDisk : rEnd ≤ s) :
    Disjoint (D.Z '' modelSupport ρ c₁ C₁ rExit rEnd upper) (curvedCut b χ) := by
  have hIndex (y : ℝ) (hy : y∈Icc 0 (my*(T/2))) : G.index y∈Icc 0 s :=
    ⟨(G.index_mem y hy).1,(G.index_mem y hy).2.trans hT⟩
  have hχ (y : ℝ) (hy : y∈Icc 0 depth) : G.X y=χ (A.im-σ*y) := by
    have hg : y∈Icc 0 (my*(T/2)) := ⟨hy.1,hy.2.trans hDepthG⟩
    have hh := hK (G.index y) (hIndex y hg)
    change (D.Z (-(G.index y:ℂ))).im ∈ Icc (-b) b ∧
      (D.Z (-(G.index y:ℂ))).re = χ (D.Z (-(G.index y:ℂ))).im at hh
    have hp : D.Z (-(G.index y:ℂ)) = (G.X y:ℂ)+((A.im-σ*y:ℝ):ℂ)*I := G.point y hg
    rw [hp] at hh
    simpa [Complex.mul_re,Complex.mul_im] using hh.2
  have hChart (y : ℝ) (hy : y∈Icc 0 (my*(T/2))) :
      L (D.Z (-(G.index y:ℂ))-A)= -(G.index y:ℂ) := by
    have hx : -(G.index y:ℂ) ∈ Metric.closedBall (0:ℂ) s := by
      simpa only [Metric.mem_closedBall,dist_zero_right,norm_neg,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (hIndex y hy).1] using (hIndex y hy).2
    exact (D.right _ hx).2
  exact firstMode_endpoint_model_disjoint_old_cut_of_inward_collar D G upper hσ hAIm hs hden
    hDepthG hDepthV hχ hChart hρ hc hC hsmall hExit₀ hExit hEnd hDisk

end
end Nuttall.DeficitII
