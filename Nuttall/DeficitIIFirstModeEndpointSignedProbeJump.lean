import Nuttall.DeficitIIFirstModeEndpointInverseRawBanks
import Nuttall.DeficitIIFirstModeLensJump
import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitIOpenedLipGraphNormalSides

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI CurvedRoot LensCommonCollar LowerEndpointGraph
open LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Literal signed stopped-row jump at a regular endpoint model point.
The inputs identify only the labels on the physical normal samples; the exact
row jump is obtained from the first-mode lens algebra. -/
theorem firstMode_endpoint_native_signed_probes_and_jump_of_labels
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
    {l : ℂ} (hl : ‖l‖ < G.Q.S)
    (hBand : if tip then d8ActualStoppedLensSeam G.E G.Q true < (D.Z l).im
      else (D.Z l).im < d8ActualStoppedLensSeam G.E G.Q false)
    (hOut : ∀ e, (G.E e).ρ < ‖D.Z l-(G.E e).chart.tip‖)
    {Xr L η B K : ℝ} {U W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hoff : D.Z l ∉ range (physicalMomentPoint a b χ))
    (hIm : (D.Z l).im ≠ 0) (hDom : D.Z l ∈ firstModeLogDomain d)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (v : ℂ) (o : ℝ) :
    let w := D.Z l
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
    let θ := lensTurnAngleAtSq ρ G.Q.c₁ G.Q.C₁
    let normal := fun s : Bool => openedLipPhysicalNormal w v (if s then o else -o)
    let label := fun s : Bool => if s then (if right then none else some false)
      else (if right then some true else none)
    let Raw := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c ell (label s) w
    let Δ := firstModeLensDelta (q:ℝ) a b d χ w
      (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
    (∀ s : Bool, ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      endpointTwoLipAngularRegion tip θ (G.F tip (normal s t)) = label s) →
    Raw true = d8RowMul (Raw false) (1+Δ) ∧
    ∀ s : Bool, ∀ k : Fin 2,
      Tendsto (fun t => (H (normal s (probe s t))).ofLp k)
        lProbe (𝓝 ((Raw s).ofLp k)) := by
  intro w H θ normal label Raw Δ hLabel
  have hActual := firstModeStoppedH_eventually_eq_endpointRaw_of_inverseModel G F₁ F₂
    q p a b u h R lam d ε ρ χ c ell tip D C hF hOrder hl hBand hOut
  refine ⟨?_,?_⟩
  · have hj := firstMode_lipRawRow_jump q p a b u h R lam d ε χ c ell w
    cases right
    · exact hj.2
    · exact hj.1
  · intro s k
    have hN : Tendsto (normal s) (𝓝[>] (0:ℝ)) (𝓝 w) :=
      openedLipPhysicalNormal_tendsto w v (if s then o else -o)
    let F := firstModeLipRawRow q p a b u h R lam d ε χ c ell (label s)
    have hA := firstModeLipRawRow_analyticAt_signed (q:=q) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      HS hd hu c ell (label s) hI hoff hIm (Or.inr hDom) k
    have hEq : (fun t => (F (normal s t)).ofLp k) =ᶠ[𝓝[>] (0:ℝ)]
        (fun t => (H (normal s t)).ofLp k) := by
      filter_upwards [hN.eventually hActual,hLabel s] with t ht htL
      change H (normal s t) = firstModeLipRawRow q p a b u h R lam d ε χ c ell
        (endpointTwoLipAngularRegion tip θ (G.F tip (normal s t))) (normal s t) at ht
      rw [htL] at ht
      exact (congrArg (fun z : D8Row => z.ofLp k) ht).symm
    have hR₀ : Tendsto (fun t => (F (normal s t)).ofLp k)
        (𝓝[>] (0:ℝ)) (𝓝 ((Raw s).ofLp k)) :=
      hA.continuousAt.tendsto.comp hN
    exact (hR₀.congr' hEq).comp (hProbe s)

end
end Nuttall.DeficitII
