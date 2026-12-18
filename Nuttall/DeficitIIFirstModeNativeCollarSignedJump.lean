import Nuttall.DeficitIIFirstModeEndpointActualCollarSignedJump
import Nuttall.DeficitIIFirstModeExactNativeCollarChildProbe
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

/-- Signed first-mode traces on the exact native indexed collar and its unshifted physical parameter. -/
theorem firstMode_native_collar_signed_probe_jump
    {ν : Type*} {lProbe : Filter ν}
    (probe : Bool → ν → ℝ) (hProbe : ∀ s, Tendsto (probe s) lProbe (𝓝[>] (0:ℝ)))
    (G : D10ActualStoppedContour) (F₁ F₂ : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip right : Bool)
    {Lc : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip) D.Z D.Z₁ (sideSign tip))
    (hF : ∀ z, G.F tip z = Lc (z-(G.E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false ≤ d8ActualStoppedLensSeam G.E G.Q true)
    (hZ : (G.E tip).chart.Z = D.Z)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (i : Fin (d8StoppedArcParents G.E G.N G.R
      (.inl (tip,.inr (some (endpointLensUpper tip right))))).count) (s : ℝ)
    (hρ : 0 < (G.E tip).ρ) (hρb : (G.E tip).ρ < b) (hDepth : G.Q.V*G.Q.S ≤ b)
    (hA : (G.E tip).chart.tip = cartPoint a (sideSign tip*b))
    (hStop : ((G.E tip).collar (endpointLensUpper tip right)).stop = G.Q.C₁*(G.E tip).ρ) (hCap : G.Q.C₁*(G.E tip).ρ < G.Q.S)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hCutSlit : ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ Complex.slitPlane, D.Z l ∉ curvedCut b χ)
    (hAnalytic : AnalyticOnNhd ℂ Lc (ball (0:ℂ) G.Q.R))
    {Xr L η B K : ℝ} {U W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c)) :
    let k := endpointLensUpper tip right
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inl (tip,.inr (some k)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let P := (G.E tip).collar k
    let w := A.point s
    let H := firstModeStoppedH G q p a b u h R lam d ε (G.E tip).ρ χ c ell
    let Raw := fun f : Bool => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if f then (if right then some false else none) else (if right then none else some true)) w
    let Δ := firstModeLensDelta (q:ℝ) a b d χ w
      (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
    s ∈ A.support → s ∈ Ioo 0 P.len →
    (if tip then d8ActualStoppedLensSeam G.E G.Q true < w.im
      else w.im < d8ActualStoppedLensSeam G.E G.Q false) →
    (∀ e, (G.E e).ρ < ‖w-(G.E e).chart.tip‖) →
    w.im ≠ 0 → w ∈ firstModeLogDomain d →
    Raw true = d8RowMul (Raw false) (1+Δ) ∧
    ∀ f : Bool, ∀ k : Fin 2,
      Tendsto (fun t => (H (d10StoppedProbe circle kind (if f then 1 else -1) (probe f t) j s)).ofLp k) lProbe (𝓝 ((Raw f).ofLp k)) := by
  intro k j A P w H Raw Δ hs hsI hBand hOut hIm hDom
  obtain ⟨_,hp,_,hN⟩ := firstMode_actual_native_collar_probes_eq_parent G tip right circle kind i s hs
  have hw : w = P.point s := hp
  have h := firstMode_actual_collar_signed_probe_jump probe hProbe G F₁ F₂ q p a b u h R lam d ε
    (G.E tip).ρ χ c ell tip right D C hF hOrder P s hZ rfl ((G.E tip).side k)
    hρ hρb hDepth hA hStop hCap hχ hEnds hCutSlit hAnalytic HS hd hu hI
    hsI (hw ▸ hBand) (hw ▸ hOut) (hw ▸ hIm) (hw ▸ hDom)
  change _ ∧ _ at h
  refine ⟨?_,?_⟩
  · simpa only [Raw,Δ,hw] using h.1
  · intro f m
    have hh := h.2 f m
    have hNeg (t : ℝ) :
        d10StoppedProbe circle kind (-1) t j s =
          openedLipPhysicalNormal (P.point s) (P.velocity s) (-(if tip then -1 else 1 : ℝ)) t := by
      simpa only [mul_neg_one] using hN (-1) t
    have hPos (t : ℝ) :
        d10StoppedProbe circle kind 1 t j s =
          openedLipPhysicalNormal (P.point s) (P.velocity s) (if tip then -1 else 1 : ℝ) t := by
      simpa only [mul_one] using hN 1 t
    cases f
    · simpa only [H,Raw,hw,Bool.false_eq_true,if_false,hNeg] using hh
    · simpa only [H,Raw,hw,if_true,hPos] using hh

end
end Nuttall.DeficitII
