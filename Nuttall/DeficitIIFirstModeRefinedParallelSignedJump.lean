import Nuttall.DeficitIIFirstModeEndpointActualParallelSignedJump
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
theorem firstMode_refined_parallel_signed_probe_jump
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
    s ∈ A.support → x ∈ Ioo 0 (cauchyCurveArclength vv (2*d₁) stop) →
    ‖l‖ < G.Q.S →
    (if tip then d8ActualStoppedLensSeam G.E G.Q true < w.im
      else w.im < d8ActualStoppedLensSeam G.E G.Q false) →
    (∀ e, (G.E e).ρ < ‖w-(G.E e).chart.tip‖) →
    w ∉ range (physicalMomentPoint a b χ) →
    w.im ≠ 0 → w ∈ firstModeLogDomain d →
    Raw true = d8RowMul (Raw false) (1+Δ) ∧
    ∀ f : Bool, ∀ k : Fin 2,
      Tendsto (fun t => (H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
        (if f then 1 else -1) (probe f t) j s)).ofLp k) lProbe (𝓝 ((Raw f).ofLp k)) := by
  intro j A x bank d₁ vv rad V l w H Raw Δ hs hx hl hBand hOut hoff hIm hDom
  obtain ⟨hp,_,hN⟩ :=
    firstMode_native_parallel_child_probes_eq_parent G tip right D hLiteral circle i s hs
  have hw : w = D.Z l := hp
  have hr (τ t : ℝ) :
      d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction) τ t j s =
        openedLipPhysicalNormal (D.Z l) (V x) ((if tip then -1 else 1 : ℝ)*τ) t := hN τ t
  have h := firstMode_actual_parallel_signed_probe_jump probe hProbe G F₁ F₂ q p a b u h R lam d ε ρ
    χ c ell tip right D C hF hOrder x hρ hSmall hdlo hdhi stop hStop hCap hAnalytic HS hd hu hI
    hx hl (hw ▸ hBand) (hw ▸ hOut) (hw ▸ hoff) (hw ▸ hIm) (hw ▸ hDom)
  change _ ∧ _ at h
  refine ⟨?_,?_⟩
  · simpa only [Raw,Δ,hw] using h.1
  · intro f k
    have h₀ := h.2 f k
    cases f
    · simpa only [H,Raw,hw,Bool.false_eq_true,if_false,hr,mul_neg_one] using h₀
    · simpa only [H,Raw,hw,if_true,hr,mul_one] using h₀

end
end Nuttall.DeficitII
