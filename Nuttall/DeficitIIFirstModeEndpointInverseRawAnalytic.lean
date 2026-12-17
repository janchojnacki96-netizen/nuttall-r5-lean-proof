import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitICauchyActualStoppedHEndpointModelGerm

namespace Nuttall.DeficitII
open Complex Set Metric MeasureTheory Nuttall.DeficitI CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound
noncomputable section
set_option autoImplicit false

/-- On the inward endpoint model the same tube controls both candidate angular
branches, including a branch not chosen by the raw value at the boundary.
This proves their analyticity at the endpoint point without an active-label
assumption at that point. -/
theorem firstMode_endpoint_inverse_model_all_raw_branches_analytic
    {Q : Scales} {A l : ℂ} {Lc F F₁ F₂ : ℂ → ℂ}
    {σ dlo dhi : ℝ} (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ σ)
    {q p : ℕ} {a b u h R lam d ε ρ M Xr L η B K : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hCenter : A ∈ curvedCut b χ)
    (hl : l ∈ closedBall (0:ℂ) Q.S)
    (hRadius : Q.V*‖l‖ < M*ρ)
    (hCut : D.Z l ∉ curvedCut b χ)
    (hRay : D.Z l ∉ physicalUpwardRayCarrier a b)
    (hIm : (D.Z l).im ≠ 0)
    (hd : 0 < d) (hu : 0 < u) (c : Fin p → ℂ) (ell : ℂ)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (region : Option Bool) (k : Fin 2) :
    AnalyticAt ℂ (fun z =>
      (firstModeLipRawRow q p a b u h R lam d ε χ c ell region z).ofLp k) (D.Z l) := by
  have hS : 0 ≤ Q.S := (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le
  have hDist := C.distortion 0 (mem_closedBall_self hS) l hl
  rw [C.zero,sub_zero] at hDist
  have hDom : D.Z l ∈ firstModeLogDomain d := by
    apply HS.tube_subset
    change infDist (D.Z l) (curvedCut b χ) < M*ρ
    calc
      _ ≤ dist (D.Z l) A := infDist_le_dist_of_mem hCenter
      _ = ‖D.Z l - A‖ := dist_eq_norm _ _
      _ ≤ Q.V*‖l‖ := hDist
      _ < M*ρ := hRadius
  have hoff : D.Z l ∉ range (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq ⟨HS.graph.left_end,HS.graph.right_end⟩]
    exact fun hz => hz.elim hCut hRay
  exact firstModeLipRawRow_analyticAt_signed (q:=q) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
    HS hd hu c ell region hI hoff hIm (Or.inr hDom) k

end
end Nuttall.DeficitII
