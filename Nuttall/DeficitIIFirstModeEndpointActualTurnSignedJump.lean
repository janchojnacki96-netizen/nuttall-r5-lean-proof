import Nuttall.DeficitIIFirstModeEndpointSignedProbeJump
import Nuttall.DeficitILensNativeTurnAngularSelection

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI CurvedRoot LensCommonCollar LowerEndpointGraph
open LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- On the exact native turning frame the two signed labels are selected by
the actual analytic chart; the exact first-mode jump follows with no input
about the labels. -/
theorem firstMode_actual_turn_signed_probe_jump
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
    (s : ℝ)
    (hρ : 0 < ρ) (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hCap : 2*(G.Q.C₁*ρ) < G.Q.S)
    (hAnalytic : AnalyticOnNhd ℂ Lc (ball (0:ℂ) G.Q.R))
    {Xr L η B K : ℝ} {U W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c)) :
    let T := D.nativeTurnFrame ρ G.Q.c₁ G.Q.C₁ tip right
    let l := T.model (T.rad s)
    let w := T.point s
    let o : ℝ := if tip then -1 else 1
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
    let Raw := fun f : Bool => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if f then (if right then some false else none) else (if right then none else some true)) w
    let Δ := firstModeLensDelta (q:ℝ) a b d χ w
      (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
    s ∈ Icc 0 T.len →
    ‖l‖ < G.Q.S →
    (if tip then d8ActualStoppedLensSeam G.E G.Q true < w.im
      else w.im < d8ActualStoppedLensSeam G.E G.Q false) →
    (∀ e, (G.E e).ρ < ‖w-(G.E e).chart.tip‖) →
    w ∉ range (physicalMomentPoint a b χ) →
    w.im ≠ 0 → w ∈ firstModeLogDomain d →
    Raw true = d8RowMul (Raw false) (1+Δ) ∧
    ∀ f : Bool, ∀ k : Fin 2,
      Tendsto (fun t => (H (openedLipPhysicalNormal w (T.tangent s) (if f then o else -o)
        (probe f t))).ofLp k) lProbe (𝓝 ((Raw f).ofLp k)) := by
  intro T l w o H Raw Δ hs hl hBand hOut hoff hIm hDom
  have hC : 0 < G.Q.C₁ := by linarith only [G.Q.c₁_pos,hSmall]
  have hLabels := D.actual_lensTurn_angular_banks (s:=s) tip right hρ G.Q.c₁_pos hC
    hSmall hdlo hdhi hCap hAnalytic hs
  have hW : w = D.Z l := rfl
  have hTheta (f : Bool) :
      ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
        endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ G.Q.c₁ G.Q.C₁)
          (G.F tip (openedLipPhysicalNormal (D.Z l) (T.tangent s)
            (if f then o else -o) t)) =
        (if f then (if !right then none else some false)
          else (if !right then some true else none)) := by
    cases f
    · filter_upwards [hLabels.2] with t ht
      rw [hF,←hW]
      cases right <;> simpa only [NativeLensTurnFrame.normalProbe,T,o,mul_neg_one,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] using ht
    · filter_upwards [hLabels.1] with t ht
      rw [hF,←hW]
      cases right <;> simpa only [NativeLensTurnFrame.normalProbe,T,o,mul_one,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] using ht
  have hResult := firstMode_endpoint_native_signed_probes_and_jump_of_labels probe hProbe
    G F₁ F₂ q p a b u h R lam d ε ρ χ c ell tip (!right) D C hF hOrder
    hl (hW ▸ hBand) (hW ▸ hOut) HS (hW ▸ hoff) (hW ▸ hIm) (hW ▸ hDom)
    hd hu hI (T.tangent s) o hTheta
  cases right <;> simpa only [Raw,Δ,H,hW,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] using hResult

end
end Nuttall.DeficitII
