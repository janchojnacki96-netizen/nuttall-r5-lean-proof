import Nuttall.DeficitIIFirstModeRefinedParallelModelRadiusJump
import Nuttall.DeficitIIFirstModeRefinedEndpointRegularHeightGuards
import Nuttall.DeficitIIFirstModeRadialChildCalendarAnalyticGuards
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

/-- Signed first-mode traces on the literal refined parallel at a regular height. All pointwise admissions come from its original marked atlas. -/
theorem firstMode_refined_parallel_jump_of_calendar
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
    (stop : Bool → Bool → ℝ)
    {gL gC gU : ℝ → ℝ} {eL eR e₀ e₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL gC gU eL eR e₀ e₁)
    (hZ : (G.E tip).chart.Z = D.Z) (hRad : (G.E tip).ρ = ρ)
    (hDhi : 2*dhi ≤ G.Q.C₁)
    (hTiny : G.Q.V*(2*(G.Q.C₁*ρ)) < G.Q.my*G.Q.t₀)
    (hTips : 2*b ≤ ‖(G.E tip).chart.tip-(G.E (!tip)).chart.tip‖)
    (hDepth : G.Q.V*G.Q.S ≤ b) (hOpp : (G.E (!tip)).ρ < b)
    (hStopY : (D.Z (lensHorizontal (G.Q.c₁*ρ) (endpointLensUpper tip right) (stop tip right))).im =
      d8ActualStoppedLensSeam G.E G.Q tip)
    (hCollarStop : ((G.E tip).collar (endpointLensUpper tip right)).stop = G.Q.C₁*ρ)
    (marks : Set ℝ)
    (hMarks : actualEndpointProfileEndpointHeights G.E G.Q.C₁ ρ G.Q.c₁ stop ⊆ marks)
    (h0 : (0:ℝ) ∈ marks)
    (hLiteral : (G.R right (.inl (tip,true))).StoppedRadialLiteral
      D (endpointLensUpper tip right) true ρ G.Q.c₁ G.Q.C₁ (stop tip right))
    (circle : Bool → ℝ)
    (i : Fin (G.R right (.inl (tip,true))).cells.count) (s : ℝ)
    (hStop : 2*(G.Q.C₁*ρ) ≤ stop tip right) (hCap : stop tip right < G.Q.S)
    (hAnalytic : AnalyticOnNhd ℂ Lc (ball (0:ℂ) G.Q.R))
    {Xr L η B K : ℝ} {W : Set ℂ} {M rEnd rExitL rExitU : ℝ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t ∈ Icc 0 G.Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hL : stop false right ≤ rEnd) (hU : stop true right ≤ rEnd)
    (hExit₀ : 0 < (if tip then rExitU else rExitL))
    (hExit : (if tip then rExitU else rExitL) ≤ G.Q.C₁*ρ)
    (hEnd : 2*(G.Q.C₁*ρ) ≤ rEnd) (hDisk : rEnd ≤ G.Q.S)
    (hTube : G.Q.V*(2*G.Q.C₁) < M)
    (hA : (G.E tip).chart.tip = cartPoint a (sideSign tip*b))
    (hb : 0 < b) (hEnds : χ (-b)=a ∧ χ b=a)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c)) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,true)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let x := s + (G.R right (.inl (tip,true))).start i
    let w := A.point s
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
    let Raw := fun f : Bool => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if f then (if right then some false else none) else (if right then none else some true)) w
    let Δ := firstModeLensDelta (q:ℝ) a b d χ w
      (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
    s ∈ Ioo 0 (G.R right (.inl (tip,true))).length →
    (∀ z ∈ A.closedSource, z ∈ curvedCut b χ → z.im ∈ marks) →
    w.im ∉ marks →
    Raw true = d8RowMul (Raw false) (1+Δ) ∧
    ∀ f : Bool, ∀ k : Fin 2,
      Tendsto (fun t => (H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
        (if f then 1 else -1) (probe f t) j s)).ofLp k) lProbe (𝓝 ((Raw f).ofLp k)) := by
  intro j A w H Raw Δ hs hContact hY
  have hc := hLiteral.nativeCell i
  have hsSupp : s ∈ A.support := by
    change s ∈ ((G.R right (.inl (tip,true))).cells.source i).support
    rw [hc.support]
    exact Ioo_subset_Icc_self hs
  have hz : w ∈ A.closedSource := subset_closure ⟨s,hsSupp,rfl⟩
  have hPar : j.1 = actualEndpointProfileParent tip right (some true) := rfl
  obtain ⟨hIm,hOut,hBand⟩ := firstMode_refined_endpoint_point_regular_height_guards
    G.E G.Q G.N G.R tip right D C hF hZ hRad hdhi hDhi hSmall hTiny hTips hDepth hOpp
    stop (hStop.trans hCap.le) hCap.le hStop hStopY N hCollarStop (some true) marks hMarks j hPar hY h0 hz
  obtain ⟨hoff,hDom⟩ := firstMode_actual_radial_child_analytic_guards_of_calendar
    G tip right true stop N hL hU i s D C hZ HS hAxis hρ hSmall hExit₀ hExit hEnd hDisk hTube
    hA hb hDepth hEnds marks hsSupp hContact hY
  exact firstMode_refined_parallel_probe_jump_of_model_radius probe hProbe G F₁ F₂ q p a b u h R lam d ε ρ
    χ c ell tip right D C hF hOrder
    hρ hSmall hdlo hdhi (stop tip right) hLiteral circle i s hStop hCap
    hAnalytic HS hd hu hI hs hBand hOut hoff hIm hDom

end
end Nuttall.DeficitII
