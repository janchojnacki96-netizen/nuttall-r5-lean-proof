import Nuttall.DeficitIIFirstModeRefinedTurnSignedJump
import Nuttall.DeficitIINativeCellStrictParentParameter
import Nuttall.DeficitIIFirstModeExactNativeTurnChildProbe
import Nuttall.DeficitILensNativeTurnAngularSelection

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar LowerEndpointGraph
open LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Both literal normal samples on the refined turn cell inherit the same exact first-mode jump as its parent. -/
theorem firstMode_refined_turn_signed_probe_jump_of_interior
    {ν : Type*} {lProbe : Filter ν}
    (probe : Bool → ν → ℝ) (hProbe : ∀ s, Tendsto (probe s) lProbe (𝓝[>] (0:ℝ)))
    (G : D10ActualStoppedContour) (F₁ F₂ : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip right : Bool)
    {Lc : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip) D.Z D.Z₁ (sideSign tip))
    (hF : ∀ z, G.F tip z = Lc (z-(G.E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false ≤ d8ActualStoppedLensSeam G.E G.Q true)
    {stop : ℝ}
    (hLiteral : (G.R right (.inl (tip,false))).StoppedRadialLiteral
      D (endpointLensUpper tip right) false ρ G.Q.c₁ G.Q.C₁ stop)
    (circle : Bool → ℝ)
    (i : Fin (G.R right (.inl (tip,false))).cells.count) (s : ℝ)
    (hρ : 0 < ρ) (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hCap : 2*(G.Q.C₁*ρ) < G.Q.S)
    (hAnalytic : AnalyticOnNhd ℂ Lc (ball (0:ℂ) G.Q.R))
    {Xr L η B K : ℝ} {U W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c)) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,false)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let x := s + (G.R right (.inl (tip,false))).start i
    let T := D.nativeTurnFrame ρ G.Q.c₁ G.Q.C₁ tip right
    let w := A.point s
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
    let Raw := fun f : Bool => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if f then (if right then some false else none) else (if right then none else some true)) w
    let Δ := firstModeLensDelta (q:ℝ) a b d χ w
      (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
    s ∈ Ioo 0 (G.R right (.inl (tip,false))).length →
    (if tip then d8ActualStoppedLensSeam G.E G.Q true < w.im
      else w.im < d8ActualStoppedLensSeam G.E G.Q false) →
    (∀ e, (G.E e).ρ < ‖w-(G.E e).chart.tip‖) →
    w ∉ range (physicalMomentPoint a b χ) →
    w.im ≠ 0 → w ∈ firstModeLogDomain d →
    Raw true = d8RowMul (Raw false) (1+Δ) ∧
    ∀ f : Bool, ∀ k : Fin 2,
      Tendsto (fun t => (H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
        (if f then 1 else -1) (probe f t) j s)).ofLp k) lProbe (𝓝 ((Raw f).ofLp k)) := by
  intro j A x T w H Raw Δ hs hBand hOut hoff hIm hDom
  have hc := hLiteral.nativeCell i
  change CauchyNativeParentArcCell A T.point T.tangent T.len
    ((G.R right (.inl (tip,false))).start i)
    (d8LensSubdivisionCurvature dlo dhi G.Q.K ρ G.Q.C₁)
    ((G.R right (.inl (tip,false))).length) at hc
  have hS : s ∈ A.support := by rw [hc.support]; exact Ioo_subset_Icc_self hs
  have hx : x ∈ Icc 0 T.len := Ioo_subset_Icc_self (native_cell_shift_mem_parent_open hc hs)
  have hc₁ : 0 < G.Q.C₁ := by linarith only [G.Q.c₁_pos,hSmall]
  have hreg := D.nativeTurnFrame_regular tip right hρ G.Q.c₁_pos hc₁ hSmall hdlo hdhi hCap
  have hr : T.rad x ∈ Icc T.start (2*T.start) := hreg.inverse_mem hx
  have hR₀ : 0 ≤ T.rad x := (mul_pos hc₁ hρ).le.trans hr.1
  have hN : ‖T.model (T.rad x)‖ = T.rad x := lensPoint_norm _ T.side _ hR₀
  have hl : ‖T.model (T.rad x)‖ < G.Q.S := by rw [hN]; exact hr.2.trans_lt hCap
  exact firstMode_refined_turn_signed_probe_jump probe hProbe G F₁ F₂ q p a b u h R lam d ε ρ
    χ c ell tip right D C hF hOrder hLiteral circle i s
    hρ hSmall hdlo hdhi hCap hAnalytic HS hd hu hI hS hx hl hBand hOut hoff hIm hDom

end
end Nuttall.DeficitII
