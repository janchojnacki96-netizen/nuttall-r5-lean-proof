import Nuttall.DeficitIIFirstModeRefinedParallelInteriorJump
import Nuttall.DeficitIINativeCellStrictParentParameter
import Nuttall.DeficitIIFirstModeExactNativeParallelChildProbe
import Nuttall.DeficitIIFirstModeEndpointParallelAngularSamples

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar LowerEndpointGraph
open LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Both normal traces on a refined parallel cell with their exact first-mode jump. -/
theorem firstMode_refined_parallel_probe_jump_of_model_radius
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
    (hρ : 0 < ρ) (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (stop : ℝ)
    (hLiteral : (G.R right (.inl (tip,true))).StoppedRadialLiteral
      D (endpointLensUpper tip right) true ρ G.Q.c₁ G.Q.C₁ stop)
    (circle : Bool → ℝ)
    (i : Fin (G.R right (.inl (tip,true))).cells.count) (s : ℝ)
    (hStop : 2*(G.Q.C₁*ρ) ≤ stop) (hCap : stop < G.Q.S)
    (hAnalytic : AnalyticOnNhd ℂ Lc (ball (0:ℂ) G.Q.R))
    {Xr L η B K : ℝ} {U W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c)) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,true)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let x := s + (G.R right (.inl (tip,true))).start i
    let bank := endpointLensUpper tip right
    let d₁ := G.Q.C₁*ρ
    let vv := d8PhysicalLensTurnD D.Z₁ ρ G.Q.c₁ G.Q.C₁ bank
    let rad := cauchyCurveArclengthInv vv (2*d₁) (d₁/2) G.Q.S
    let V := cauchyCurveArclengthTangent vv (2*d₁) (d₁/2) G.Q.S
    let l := lensTransition ρ G.Q.c₁ G.Q.C₁ bank (rad x)
    let w := A.point s
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
    let Raw := fun f : Bool => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if f then (if right then some false else none) else (if right then none else some true)) w
    let Δ := firstModeLensDelta (q:ℝ) a b d χ w
      (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
    s ∈ Ioo 0 (G.R right (.inl (tip,true))).length →
    (if tip then d8ActualStoppedLensSeam G.E G.Q true < w.im
      else w.im < d8ActualStoppedLensSeam G.E G.Q false) →
    (∀ e, (G.E e).ρ < ‖w-(G.E e).chart.tip‖) →
    w ∉ range (physicalMomentPoint a b χ) →
    w.im ≠ 0 → w ∈ firstModeLogDomain d →
    Raw true = d8RowMul (Raw false) (1+Δ) ∧
    ∀ f : Bool, ∀ k : Fin 2,
      Tendsto (fun t => (H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
        (if f then 1 else -1) (probe f t) j s)).ofLp k) lProbe (𝓝 ((Raw f).ofLp k)) := by
  intro j A x bank d₁ vv rad V l w H Raw Δ hs hBand hOut hoff hIm hDom
  have hc := hLiteral.nativeCell i
  change CauchyNativeParentArcCell A
    (cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ G.Q.c₁ G.Q.C₁ bank r))
      vv (2*d₁) (d₁/2) G.Q.S)
    V (cauchyCurveArclength vv (2*d₁) stop)
    ((G.R right (.inl (tip,true))).start i)
    (d8LensSubdivisionCurvature dlo dhi G.Q.K ρ G.Q.C₁)
    ((G.R right (.inl (tip,true))).length) at hc
  have hx : x ∈ Icc 0 (cauchyCurveArclength vv (2*d₁) stop) :=
    Ioo_subset_Icc_self (native_cell_shift_mem_parent_open hc hs)
  have hc₁ : 0 < G.Q.C₁ := by linarith only [G.Q.c₁_pos,hSmall]
  have hreg := D.regular_lensParallel bank hρ G.Q.c₁_pos hc₁ hSmall hdlo hdhi hStop hCap
  have hr : rad x ∈ Icc (2*d₁) stop := hreg.inverse_mem hx
  have hd₁ : 0 < d₁ := mul_pos hc₁ hρ
  have hR₀ : 0 ≤ rad x := by linarith only [hd₁,hr.1]
  have hN : ‖l‖ = rad x := lensPoint_norm _ bank _ hR₀
  have hl : ‖l‖ < G.Q.S := by rw [hN]; exact hr.2.trans_lt hCap
  exact firstMode_refined_parallel_signed_probe_jump_of_interior probe hProbe G F₁ F₂ q p a b u h R lam d ε ρ
    χ c ell tip right D C hF hOrder hρ hSmall hdlo hdhi stop hLiteral circle i s
    hStop hCap hAnalytic HS hd hu hI hs hl hBand hOut hoff hIm hDom

end
end Nuttall.DeficitII
