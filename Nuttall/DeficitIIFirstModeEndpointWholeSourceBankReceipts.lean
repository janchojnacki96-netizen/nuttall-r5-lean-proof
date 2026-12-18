import Nuttall.DeficitIIFirstModeEndpointNamedRawSequenceBanks
import Nuttall.DeficitIIFirstModeEndpointActualRawBankMemLp
import Nuttall.DeficitIIFirstModeEndpointNativeFiniteMeasure

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar LowerEndpointGraph
open LensActualEndpointSupport LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- The same literal banks carry both the L² bounds and the exact signed normal limits; no selection after taking limits is made. -/
theorem firstMode_refined_turn_whole_source_bank_receipt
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
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))    (hBandρ : ρ ∈ Ioc 0
      (min G.Q.ρmax (G.Q.my*(G.Q.S-G.Q.t₁)/(8*G.Q.V*(G.Q.C₁+1)))))
    (hBandStop : stop tip right ∈ Icc G.Q.lower G.Q.upper) :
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
    MemLp Hp 2 μ ∧ MemLp Hm 2 μ ∧
    ∀ᵐ s ∂μ, Hp s = d8RowMul (Hm s) (1+Δ s) ∧
      Tendsto (fun n => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction) 1 (κ n) j s))
        atTop (𝓝 (Hp s)) ∧
      Tendsto (fun n => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction) (-1) (κ n) j s))
        atTop (𝓝 (Hm s)) := by
  intro j A H Hp Hm Δ μ bad hEndpoints hFinite hContact
  have C' : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip)
      D.Z D.Z₁ (if tip then 1 else -1) := by
    cases tip <;> simpa [sideSign] using C
  have hA' : (G.E tip).chart.tip = cartPoint a (if tip then b else -b) := by
    cases tip <;> simpa [sideSign] using hA
  have hVol : (volume : Measure ℝ) A.support < ⊤ :=
    firstMode_refined_radial_source_measure_lt_top G tip right false D hLiteral i
  have hLp (tag : Option Bool) :
      MemLp (fun s => firstModeLipRawRow q p a b u h R lam d ε χ c ell tag (A.point s)) 2 μ :=
    firstMode_refined_endpoint_raw_bank_memLp G tip right (some false) (ρ) stop N
      hCollarStop j rfl D C' hZ HS hAxis hBandρ hSmall hBandStop hTube hA' hb hDepth hEnds c ell hd hu hI tag hVol
  have hPoint := firstMode_refined_turn_named_raw_sequence_banks
    κ hκ G F₁ F₂ q p a b u h R lam d ε ρ χ c ell tip right D C hF hOrder stop N hZ hRad hDhi hTiny hTips
    hDepth hOpp hStopY hCollarStop marks hMarks h0 hLiteral circle i hρ hSmall hdlo hdhi hCap hStop hStopS hAnalytic HS hAxis hL hU hExit₀ hExit hEnd hDisk hTube hA hb hEnds hd hu hI
    hEndpoints hFinite hContact
  have toRow (g : ℕ → D8Row) (v : D8Row)
      (hg : ∀ k : Fin 2, Tendsto (fun n => (g n).ofLp k) atTop (𝓝 (v.ofLp k))) :
      Tendsto g atTop (𝓝 v) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hg)
  refine ⟨hLp _,hLp _,?_⟩
  filter_upwards [hPoint] with s hs
  exact ⟨hs.1,toRow _ _ (fun k => (hs.2 k).1),toRow _ _ (fun k => (hs.2 k).2)⟩

/-- The same literal banks carry both the L² bounds and the exact signed normal limits; no selection after taking limits is made. -/
theorem firstMode_refined_parallel_whole_source_bank_receipt
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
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
    (i : Fin (G.R right (.inl (tip,true))).cells.count)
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
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))    (hBandρ : ρ ∈ Ioc 0
      (min G.Q.ρmax (G.Q.my*(G.Q.S-G.Q.t₁)/(8*G.Q.V*(G.Q.C₁+1)))))
    (hBandStop : stop tip right ∈ Icc G.Q.lower G.Q.upper) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,true)),i⟩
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
    MemLp Hp 2 μ ∧ MemLp Hm 2 μ ∧
    ∀ᵐ s ∂μ, Hp s = d8RowMul (Hm s) (1+Δ s) ∧
      Tendsto (fun n => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction) 1 (κ n) j s))
        atTop (𝓝 (Hp s)) ∧
      Tendsto (fun n => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction) (-1) (κ n) j s))
        atTop (𝓝 (Hm s)) := by
  intro j A H Hp Hm Δ μ bad hEndpoints hFinite hContact
  have C' : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip)
      D.Z D.Z₁ (if tip then 1 else -1) := by
    cases tip <;> simpa [sideSign] using C
  have hA' : (G.E tip).chart.tip = cartPoint a (if tip then b else -b) := by
    cases tip <;> simpa [sideSign] using hA
  have hVol : (volume : Measure ℝ) A.support < ⊤ :=
    firstMode_refined_radial_source_measure_lt_top G tip right true D hLiteral i
  have hLp (tag : Option Bool) :
      MemLp (fun s => firstModeLipRawRow q p a b u h R lam d ε χ c ell tag (A.point s)) 2 μ :=
    firstMode_refined_endpoint_raw_bank_memLp G tip right (some true) (ρ) stop N
      hCollarStop j rfl D C' hZ HS hAxis hBandρ hSmall hBandStop hTube hA' hb hDepth hEnds c ell hd hu hI tag hVol
  have hPoint := firstMode_refined_parallel_named_raw_sequence_banks
    κ hκ G F₁ F₂ q p a b u h R lam d ε ρ χ c ell tip right D C hF hOrder hρ hSmall hdlo hdhi stop N hZ
    hRad hDhi hTiny hTips hDepth hOpp hStopY hCollarStop marks hMarks h0 hLiteral circle i hStop hCap hAnalytic HS hAxis hL hU hExit₀ hExit hEnd hDisk hTube hA hb hEnds hd hu hI
    hEndpoints hFinite hContact
  have toRow (g : ℕ → D8Row) (v : D8Row)
      (hg : ∀ k : Fin 2, Tendsto (fun n => (g n).ofLp k) atTop (𝓝 (v.ofLp k))) :
      Tendsto g atTop (𝓝 v) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hg)
  refine ⟨hLp _,hLp _,?_⟩
  filter_upwards [hPoint] with s hs
  exact ⟨hs.1,toRow _ _ (fun k => (hs.2 k).1),toRow _ _ (fun k => (hs.2 k).2)⟩

/-- The same literal banks carry both the L² bounds and the exact signed normal limits; no selection after taking limits is made. -/
theorem firstMode_native_collar_whole_source_bank_receipt
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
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
      (.inl (tip,.inr (some (endpointLensUpper tip right))))).count)
    (hρ : 0 < (G.E tip).ρ) (hρb : (G.E tip).ρ < b) (hDepth : G.Q.V*G.Q.S ≤ b)
    (hA : (G.E tip).chart.tip = cartPoint a (sideSign tip*b))
    (hStop : ((G.E tip).collar (endpointLensUpper tip right)).stop = G.Q.C₁*(G.E tip).ρ) (hCap : G.Q.C₁*(G.E tip).ρ < G.Q.S)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hCutSlit : ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ Complex.slitPlane, D.Z l ∉ curvedCut b χ)
    (hAnalytic : AnalyticOnNhd ℂ Lc (ball (0:ℂ) G.Q.R))
    (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁) (hdhi : 0 < dhi) (hDhi : 2*dhi ≤ G.Q.C₁)
    (hTiny : G.Q.V*(2*(G.Q.C₁*(G.E tip).ρ)) < G.Q.my*G.Q.t₀)
    (hTips : 2*b ≤ ‖(G.E tip).chart.tip-(G.E (!tip)).chart.tip‖)
    (hOpp : (G.E (!tip)).ρ < b)
    (stop : Bool → Bool → ℝ)
    (hTurn : 2*(G.Q.C₁*(G.E tip).ρ) ≤ G.Q.S)
    (hStopS : stop tip right ≤ G.Q.S) (hStopLo : 2*(G.Q.C₁*(G.E tip).ρ) ≤ stop tip right)
    (hStopY : (D.Z (lensHorizontal (G.Q.c₁*(G.E tip).ρ) (endpointLensUpper tip right)
      (stop tip right))).im = d8ActualStoppedLensSeam G.E G.Q tip)
    {gL gC gU : ℝ → ℝ} {eL eR e₀ e₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      (G.E tip).ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL gC gU eL eR e₀ e₁)
    (marks : Set ℝ)
    (hMarks : actualEndpointProfileEndpointHeights G.E G.Q.C₁ (G.E tip).ρ G.Q.c₁ stop ⊆ marks)
    (h0 : (0:ℝ) ∈ marks)
    {Xr L η B K M : ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) (M*(G.E tip).ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t ∈ Icc 0 G.Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hUpperLo : 2*(G.Q.C₁*(G.E tip).ρ) ≤ G.Q.upper) (hUpperHi : G.Q.upper ≤ G.Q.S)
    (hTube : G.Q.V*(2*G.Q.C₁) < M) (hb : 0 < b)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))    (hBandρ : (G.E tip).ρ ∈ Ioc 0
      (min G.Q.ρmax (G.Q.my*(G.Q.S-G.Q.t₁)/(8*G.Q.V*(G.Q.C₁+1)))))
    (hBandStop : stop tip right ∈ Icc G.Q.lower G.Q.upper) :
    let k := endpointLensUpper tip right
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inl (tip,.inr (some k)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let P := (G.E tip).collar k
    let H := firstModeStoppedH G q p a b u h R lam d ε (G.E tip).ρ χ c ell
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
    MemLp Hp 2 μ ∧ MemLp Hm 2 μ ∧
    ∀ᵐ s ∂μ, Hp s = d8RowMul (Hm s) (1+Δ s) ∧
      Tendsto (fun n => H (d10StoppedProbe circle kind 1 (κ n) j s))
        atTop (𝓝 (Hp s)) ∧
      Tendsto (fun n => H (d10StoppedProbe circle kind (-1) (κ n) j s))
        atTop (𝓝 (Hm s)) := by
  intro k j A P H Hp Hm Δ μ bad hEndpoints hFinite hContact
  have C' : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip)
      D.Z D.Z₁ (if tip then 1 else -1) := by
    cases tip <;> simpa [sideSign] using C
  have hA' : (G.E tip).chart.tip = cartPoint a (if tip then b else -b) := by
    cases tip <;> simpa [sideSign] using hA
  have hVol : (volume : Measure ℝ) A.support < ⊤ :=
    firstMode_refined_collar_source_measure_lt_top G tip right i
  have hLp (tag : Option Bool) :
      MemLp (fun s => firstModeLipRawRow q p a b u h R lam d ε χ c ell tag (A.point s)) 2 μ :=
    firstMode_refined_endpoint_raw_bank_memLp G tip right none ((G.E tip).ρ) stop N
      hStop j rfl D C' hZ HS hAxis hBandρ hSmall hBandStop hTube hA' hb hDepth hEnds c ell hd hu hI tag hVol
  have hPoint := firstMode_native_collar_named_raw_sequence_banks
    κ hκ G F₁ F₂ q p a b u h R lam d ε χ c ell tip right D C hF hOrder hZ circle kind i hρ hρb hDepth hA
    hStop hCap hχ hEnds hCutSlit hAnalytic hSmall hdhi hDhi hTiny hTips hOpp stop hTurn hStopS hStopLo hStopY N marks hMarks h0 HS hAxis hUpperLo hUpperHi hTube hb hd hu hI
    hEndpoints hFinite hContact
  have toRow (g : ℕ → D8Row) (v : D8Row)
      (hg : ∀ k : Fin 2, Tendsto (fun n => (g n).ofLp k) atTop (𝓝 (v.ofLp k))) :
      Tendsto g atTop (𝓝 v) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hg)
  refine ⟨hLp _,hLp _,?_⟩
  filter_upwards [hPoint] with s hs
  exact ⟨hs.1,toRow _ _ (fun k => (hs.2 k).1),toRow _ _ (fun k => (hs.2 k).2)⟩

end
end Nuttall.DeficitII
