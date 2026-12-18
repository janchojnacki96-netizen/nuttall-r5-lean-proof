import Nuttall.DeficitIIFirstModeRefinedTurnCalendarSquareTrim
import Nuttall.DeficitIIFirstModeTurnOnPhysicalSquare
import Nuttall.DeficitIIFirstModeTrimSelectedSequenceTransfer

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar LowerEndpointGraph
open LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Carry over the physical endpoint-edge bank receipt to the globally selected native rows. -/
theorem firstMode_refined_turn_receipt_for_selected_banks_on_physical_square
    {ν : Type*} {lProbe : Filter ν}
    (probe : Bool → ν → ℝ) (hProbe : ∀ s, Tendsto (probe s) lProbe (𝓝[>] (0:ℝ)))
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
    {n : ℕ} {Y : Fin (n+2) → ℝ} {T δ : ℝ} {Γ : Set ℂ}
    (sq : D8StoppedSquareBandCoordinates G.E G.N G.R Y T Γ)
    (band : Fin (n+1)) (edge : Fin (sq.m band))
    (v : ℝ → ℝ) {l r : ℝ}
    (selectedPlus selectedMinus : ℝ → D8Row) (selectedΔ : ℝ → D8JumpMatrix)
    (hα : Y band.castSucc < Y band.castSucc+δ)
    (hαβ : Y band.castSucc+δ ≤ Y band.succ-δ)
    (hβ : Y band.succ-δ < Y band.succ) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,false)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
    let Hp := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if right then some false else none) (A.point s)
    let Hm := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if right then none else some true) (A.point s)
    let Δ := fun s => firstModeLensDelta (q:ℝ) a b d χ (A.point s)
      (phaseWithRoot a u h R lam ε (A.point s) (curvedRoot a b χ (A.point s)))
    let o : ℝ := if tip then -1 else 1
    let len := (G.R right (.inl (tip,false))).length
    let lo := Y band.castSucc
    let hi := Y band.succ
    sq.label band edge = Sum.inl j →
    (∀ k : D8StoppedArcIndex G.E G.N G.R,
      ((d10StoppedSource G.E G.N G.R k).point 0).im ∈ marks ∧
      ((d10StoppedSource G.E G.N G.R k).point
        (d8StoppedNativeHeightEndpoint G.E G.N G.R k)).im ∈ marks) →
    (∀ y ∈ Ioo lo hi, y ∉ marks) →
    (∀ z ∈ A.closedSource, z ∈ curvedCut b χ → z.im ∈ marks) →
    (StrictMonoOn (fun s => (A.point s).im) (Icc l r) ∨
      StrictAntiOn (fun s => (A.point s).im) (Icc l r)) →
    (∀ t ∈ Ioo lo hi, v t ∈ Ioo l r ∧ (A.point (v t)).im = t ∧
      A.point (v t) = cartPoint (sq.X band edge.castSucc.succ t) t ∧ v t ∈ A.support) →
    (sq.start δ band edge = min (v (lo+δ)) (v (hi-δ)) ∧
      sq.stop δ band edge = max (v (lo+δ)) (v (hi-δ))) →
    let S := uIoc (sq.start δ band edge) (sq.stop δ band edge)
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → Δ s = selectedΔ s) →
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S →
      Tendsto (fun n => H (openedLipPhysicalNormal (A.point s) (A.tangent s) o (κ n)))
        atTop (𝓝 (selectedPlus s)) ∧
      Tendsto (fun n => H (openedLipPhysicalNormal (A.point s) (A.tangent s) (-o) (κ n)))
        atTop (𝓝 (selectedMinus s))) →
    o ≠ 0 ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → selectedPlus s = d8RowMul (selectedMinus s) (1+selectedΔ s)) ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → ∀ k : Fin 2,
      Tendsto (fun v => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) o (probe true v))).ofLp k)
        lProbe (𝓝 ((selectedPlus s).ofLp k)) ∧
      Tendsto (fun v => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) (-o) (probe false v))).ofLp k)
        lProbe (𝓝 ((selectedMinus s).ofLp k))) := by
  intro j A H Hp Hm Δ o len lo hi hLabel hEnds₀ hRegular hContact hMono hInv hTrim S hDelta hSel
  have hh := firstMode_refined_turn_receipt_on_physical_square
    (lProbe := 𝓝[>] (0:ℝ)) (fun (_ : Bool) (x : ℝ) => x) (fun _ => tendsto_id)
    G F₁ F₂ q p a b u h R lam d ε ρ χ c ell tip right D C hF hOrder stop N hZ hRad hDhi hTiny hTips hDepth hOpp hStopY hCollarStop marks hMarks h0 hLiteral circle i hρ hSmall hdlo hdhi hCap hStop hStopS hAnalytic HS hAxis hL hU hExit₀ hExit hEnd hDisk hTube hA hb hEnds hd hu hI
    sq band edge v hα hαβ hβ hLabel hEnds₀ hRegular hContact hMono hInv hTrim
  exact native_trim_receipt_of_common_right_limits_and_selected_sequence probe hProbe κ hκ
    H A.point A.tangent o (sq.start δ band edge) (sq.stop δ band edge)
    Hp Hm selectedPlus selectedMinus Δ selectedΔ hh.1 hh.2.1 hh.2.2 hDelta hSel

end
end Nuttall.DeficitII
