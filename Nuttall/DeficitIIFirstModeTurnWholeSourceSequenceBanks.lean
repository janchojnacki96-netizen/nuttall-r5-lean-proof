import Nuttall.DeficitIIFirstModeTurnOnPhysicalSquare
import Nuttall.DeficitIIFirstModeD9NativeBankMajorant

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar LowerEndpointGraph
open LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- The actual endpoint bank limits hold a.e. on the whole native source: only the finite preimage of marked heights is removed. -/
theorem firstMode_refined_turn_whole_source_sequence_banks
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (G : D10ActualStoppedContour) (F₁ F₂ : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip right : Bool)
    {Lc : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip) D.Z D.Z₁ (sideSign tip))
    (hF : ∀ z, G.F tip z = Lc (z-(G.E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false ≤ d8ActualStoppedLensSeam G.E G.Q true)
    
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
    (hLiteral : (G.R right (.inl (tip,false))).StoppedRadialLiteral
      D (endpointLensUpper tip right) false ρ G.Q.c₁ G.Q.C₁ (stop tip right))
    (circle : Bool → ℝ)
    (i : Fin (G.R right (.inl (tip,false))).cells.count)
    (hρ : 0 < ρ) (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hCap : 2*(G.Q.C₁*ρ) < G.Q.S)
    (hStop : 2*(G.Q.C₁*ρ) ≤ stop tip right) (hStopS : stop tip right ≤ G.Q.S)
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
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,false)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
    let Hp := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if right then some false else none) (A.point s)
    let Hm := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if right then none else some true) (A.point s)
    let Δ := fun s => firstModeLensDelta (q:ℝ) a b d χ (A.point s)
      (phaseWithRoot a u h R lam ε (A.point s) (curvedRoot a b χ (A.point s)))
    let μ := (volume : Measure ℝ).restrict A.support
    let bad := A.support ∩ (fun s => (A.point s).im) ⁻¹' marks
    ((A.point 0).im ∈ marks ∧
      (A.point (d8StoppedNativeHeightEndpoint G.E G.N G.R j)).im ∈ marks) →
    bad.Finite →
    (∀ z ∈ A.closedSource, z ∈ curvedCut b χ → z.im ∈ marks) →
    ∀ᵐ s ∂μ, ∃ U V : D8Row, U = d8RowMul V (1+Δ s) ∧ ∀ k : Fin 2,
      Tendsto (fun n => (H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction) 1 (κ n) j s)).ofLp k)
        atTop (𝓝 (U.ofLp k)) ∧
      Tendsto (fun n => (H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction) (-1) (κ n) j s)).ofLp k)
        atTop (𝓝 (V.ofLp k)) := by
  intro j A H Hp Hm Δ μ bad hEndpoints hFinite hContact
  have ha : (A.point 0).im ∈ marks := hEndpoints.1
  have hb₀ := hEndpoints.2
  have hZero : (volume : Measure ℝ) bad = 0 := by
    first | exact hFinite.measure_zero _ | exact hFinite.countable.measure_zero _
  have hAway₀ : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ bad := by
    rw [ae_iff]
    have heq : {a : ℝ | a ∈ bad} = bad := Set.ext (fun _ => Iff.rfl)
    simpa only [not_not,heq] using hZero
  have hAway : ∀ᵐ s ∂μ, s ∉ bad :=
    (ae_restrict_iff' A.support_measurable).mpr (hAway₀.mono fun _ h _ => h)
  have hSupp : ∀ᵐ s ∂μ, s ∈ A.support := ae_restrict_mem A.support_measurable
  filter_upwards [hSupp,hAway] with s hs hNot
  have hReg : (A.point s).im ∉ marks := fun h => hNot ⟨hs,h⟩
  have hInside := firstMode_actual_radial_child_interior_of_unmarked_height G tip right false D hLiteral i s marks ha hb₀ hs hReg
  have hh := firstMode_refined_turn_jump_of_calendar (fun (_ : Bool) => κ) (fun _ => hκ)
    G F₁ F₂ q p a b u h R lam d ε ρ χ c ell tip right D C hF hOrder stop N hZ hRad hDhi hTiny hTips hDepth hOpp hStopY hCollarStop marks hMarks h0 hLiteral circle i s hρ hSmall hdlo hdhi hCap hStop hStopS hAnalytic HS hAxis hL hU hExit₀ hExit hEnd hDisk hTube hA hb hEnds hd hu hI hInside hContact hReg
  exact ⟨Hp s,Hm s,hh.1,fun k => ⟨hh.2 true k, hh.2 false k⟩⟩

end
end Nuttall.DeficitII
