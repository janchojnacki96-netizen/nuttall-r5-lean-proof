import Nuttall.DeficitIIFirstModeEndpointSignedProbeJump
import Nuttall.DeficitIIFirstModeEndpointActualCollarAngularSamples
import Nuttall.DeficitIIFirstModeActualCollarInteriorModelChart
import Nuttall.DeficitILensNativeTurnAngularSelection

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar LowerEndpointGraph
open LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Both first-mode signed limits and the exact jump on the literal straight collar, with the original normal sample. -/
theorem firstMode_actual_collar_signed_probe_jump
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
    {C₀ : CauchyLensEndpointChart} (P : CauchyLensEndpointCollar C₀ ρ) (s : ℝ)
    (hZ : C₀.Z = D.Z) (hTip : C₀.tip = (G.E tip).chart.tip)
    (hSide : P.side = endpointLensUpper tip right)
    (hρ : 0 < ρ) (hρb : ρ < b) (hDepth : G.Q.V*G.Q.S ≤ b)
    (hA : (G.E tip).chart.tip = cartPoint a (sideSign tip*b))
    (hStop : P.stop = G.Q.C₁*ρ) (hCap : G.Q.C₁*ρ < G.Q.S)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hCutSlit : ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ Complex.slitPlane, D.Z l ∉ curvedCut b χ)
    (hAnalytic : AnalyticOnNhd ℂ Lc (ball (0:ℂ) G.Q.R))
    {Xr L η B K : ℝ} {U W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c)) :
    let w := P.point s
    let o : ℝ := if tip then -1 else 1
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
    let Raw := fun f : Bool => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if f then (if right then some false else none) else (if right then none else some true)) w
    let Δ := firstModeLensDelta (q:ℝ) a b d χ w
      (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
    s ∈ Ioo 0 P.len →
    (if tip then d8ActualStoppedLensSeam G.E G.Q true < w.im
      else w.im < d8ActualStoppedLensSeam G.E G.Q false) →
    (∀ e, (G.E e).ρ < ‖w-(G.E e).chart.tip‖) →
    w.im ≠ 0 → w ∈ firstModeLogDomain d →
    Raw true = d8RowMul (Raw false) (1+Δ) ∧
    ∀ f : Bool, ∀ k : Fin 2,
      Tendsto (fun t => (H (openedLipPhysicalNormal w (P.velocity s) (if f then o else -o)
        (probe f t))).ofLp k) lProbe (𝓝 ((Raw f).ofLp k)) := by
  intro w o H Raw Δ hs hBand hOut hIm hDom
  let l := lensRay P.side (P.curveIndex s)
  obtain ⟨hw,hlStop,hl,hLocal,hFwd⟩ := firstMode_actual_collar_interior_model_chart D P hZ
    (hStop.trans_lt hCap) hs
  have hh : G.F tip = fun z => Lc (z-(G.E tip).chart.tip) := funext hF
  have C' : Chart G.Q (G.E tip).chart.tip (fun z => Lc (z-(G.E tip).chart.tip))
      (F₁ tip) (F₂ tip) D.Z D.Z₁ (sideSign tip) := hh ▸ C
  have hStrict : ‖Lc (P.point s-(G.E tip).chart.tip)‖ < G.Q.C₁*ρ := by
    rw [hFwd,←hStop]
    exact hlStop
  have hdC : 0 < G.Q.C₁*ρ := (norm_nonneg _).trans_lt hStrict
  obtain ⟨hoff,hPlus,hMinus⟩ := firstMode_actual_collar_profile_angular_labels
    G.Q tip right D C' P hZ hTip hSide hA hρ hρb (hStop.trans_lt hCap) hDepth
    hs hAnalytic hχ hEnds hCutSlit hdC hLocal hStrict
  have hW : w = D.Z l := hw
  have hTheta (f : Bool) :
      ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
        endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ G.Q.c₁ G.Q.C₁)
          (G.F tip (openedLipPhysicalNormal (D.Z l) (P.velocity s) (if f then o else -o) t)) =
        (if f then (if !right then none else some false)
          else (if !right then some true else none)) := by
    cases f
    · filter_upwards [hMinus] with t ht
      rw [hF,←hW]
      cases right <;> simpa only [w,o,mul_neg_one,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] using ht
    · filter_upwards [hPlus] with t ht
      rw [hF,←hW]
      cases right <;> simpa only [w,o,mul_one,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] using ht
  have hResult := firstMode_endpoint_native_signed_probes_and_jump_of_labels probe hProbe
    G F₁ F₂ q p a b u h R lam d ε ρ χ c ell tip (!right) D C hF hOrder
    hl (hW ▸ hBand) (hW ▸ hOut) HS (hW ▸ hoff) (hW ▸ hIm) (hW ▸ hDom)
    hd hu hI (P.velocity s) o hTheta
  cases right <;> simpa only [Raw,Δ,H,hW,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] using hResult

end
end Nuttall.DeficitII
