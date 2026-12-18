import Nuttall.DeficitIIFirstModeSignedSaddleMiddleBankReceiptsEventually
import Nuttall.DeficitIIFirstModeSquareRowsAndEdgeFragments

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance EndpointPositivity
open scoped ComplexConjugate
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- The actual ordered-fragment data produced on one square supply
the literal whole middle/splice traces, using that very inverse and calendar. -/
theorem firstMode_signed_saddle_middle_banks_of_same_fragments
    {ν : Type*} {lProbe : Filter ν}
    (probe : Bool→ν→ℝ) (hProbe : ∀ t, Tendsto (probe t) lProbe (𝓝[>] (0:ℝ)))
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    {e lam₀ ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (Sad : TempoA16Saddle e lam₀)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint Sad.a Sad.b 1) (d66Chart Sad 1) ru su dloU dhiU KU)
    (Lw : PhysicalEndpointInverseCertificate
      (endpointPoint Sad.a Sad.b (-1)) (d66Chart Sad (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|Sad.a| ≤ e)
    (hTip : (J.contour.E true).chart.tip = endpointPoint Sad.a Sad.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hU : (J.frame true).D.Z = U.Z) (hL : (J.frame false).D.Z = Lw.Z)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hDepth : Q.V*Q.S ≤ par 1) (hρ : ε^8 ∈ Ioc 0 Q.ρmax)
    {q p : ℕ} {u h R lam d Xr L η B₀ K S : ℝ} {W : Set ℂ}
    (c : Fin p → ℂ)
    (hTube : (max (Q.c₁/Q.m) 1)*(ε^8) < S)
    (hRad : ∀ tip, (J.contour.E tip).ρ < Q.my*Q.t₀)
    (hCont : ∀ y∈Ioo (-(par 1)) (par 1), ContinuousAt (supportCut par X) y)
    (HS : SzegoLocalTubeData (par 0) (par 1) Xr L η B₀ K (supportCut par X)
      (deriv (supportCut par X)) (firstModeLog d)
      (physicalCutTube (curvedCut (par 1) (supportCut par X)) S) (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u) (hh : 0 < h)
    (hR : ε^8 ≤ R) (hS : (2*max (Q.c₁/Q.m) 1)*(ε^8) < S)
    (hCross : 0 < supportCut par X 0 - ε^8)
    (ha : par 0 = u-h) (hb₂ : (par 1)^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hCentralL : c64CentralLo J.contour < 0) (hCentralU : 0 < c64CentralHi J.contour)
    (hI : Integrable (firstModeSourceDensity q p (par 0) (par 1) d ε (supportCut par X) c))
    (marks : Finset ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (right : Bool) (splice : Option Bool)
    (child : Fin (J.contour.R right (Sum.inr splice)).cells.count)
    {n : ℕ} (Y : Fin (n+2) → ℝ) (_hSort : StrictMono Y)
    (_h0 : (0:ℝ) ∈ Set.range Y)
    (_hlo : d8ActualStoppedLensSeam J.contour.E Q false ∈ Set.range Y)
    (_hhi : d8ActualStoppedLensSeam J.contour.E Q true ∈ Set.range Y),
    let G := J.contour
    let χ := supportCut par X
    let D := fun tip => (J.frame tip).D
    let src : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R src
    let C := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ (par 1) χ
    let B := (d8ActualTrimmedSquareHeightGaps (insert (-T) (insert T marks)) (-T) T : Set (ℝ×ℝ))
    ∀ (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T (⋃ j, C j))
      (bandOf : Fin (n+1) ≃ B)
      (hBand : ∀ i, (bandOf i).1 = (Y i.castSucc,Y i.succ))
      (rows : ∀ e : B, ∀ j : D8AugmentedHeightParent G.E G.N G.R,
        D8HeightBandArcRows (C j) e.1.1 e.1.2)
      (ord : ∀ i, Fin (P.m i) ≃ Sigma (fun j => Fin (rows (bandOf i) j).count))
      (hLabels : ∀ i e, P.label i e = (ord i e).1)
      (hCoords : ∀ i e t, P.X i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X (ord i e).2 t ∧
        P.X₁ i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X₁ (ord i e).2 t ∧
        P.X₂ i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X₂ (ord i e).2 t)
      (inv : ∀ i, Fin (P.m i) → ℝ → ℝ),
      (∀ j k, j ≠ k → ∀ z ∈ C j ∩ C k, z.im ∈ marks) →
      ∀ (lb ub : ∀ i, Fin (P.m i) → ℝ),
      (∀ i e j, P.label i e = Sum.inl j →
        let N := d10StoppedSource G.E G.N G.R j
        (StrictMonoOn (fun s => (N.point s).im) (Icc (lb i e) (ub i e)) ∨
          StrictAntiOn (fun s => (N.point s).im) (Icc (lb i e) (ub i e))) ∧
        (∀ s ∈ Ioo (lb i e) (ub i e), HasDerivAt N.point (N.tangent s) s) ∧
        ContinuousOn (fun s => (N.tangent s).im) (Ioo (lb i e) (ub i e)) ∧
        (∀ t ∈ Ioo (Y i.castSucc) (Y i.succ),
          inv i e t ∈ Ioo (lb i e) (ub i e) ∧ (N.point (inv i e t)).im = t ∧
          N.point (inv i e t) = cartPoint (P.X i e.castSucc.succ t) t ∧
          P.X₁ i e.castSucc.succ t = (N.tangent (inv i e t)).re / (N.tangent (inv i e t)).im ∧
          (N.tangent (inv i e t)).im ≠ 0) ∧
        (∀ t ∈ Ioo (Y i.castSucc) (Y i.succ),
          inv i e t ∈ N.support ∧ N.point (inv i e t) ∉ curvedCut (par 1) χ)) →
      (∀ j : D8StoppedArcIndex G.E G.N G.R,
        ((d10StoppedSource G.E G.N G.R j).point 0).im ∈ marks ∧
        ((d10StoppedSource G.E G.N G.R j).point
          (d8StoppedNativeHeightEndpoint G.E G.N G.R j)).im ∈ marks) →
      let ell := upperVerticalGConstant (par 0) u h R lam ε
      let H := firstModeStoppedH G q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell
      let Raw := firstModeLipRawRow q p (par 0) (par 1) u h R lam d ε χ c ell
      let tagW := if right then some false else none
      let tagE := if right then none else some true
      MemLp (fun s => Raw tagW (A.point s)) 2 (volume.restrict A.support) ∧
      MemLp (fun s => Raw tagE (A.point s)) 2 (volume.restrict A.support) ∧
      (∀ᵐ s ∂(volume : Measure ℝ).restrict A.support, let w := A.point s
        let Δ := firstModeLensDelta (q:ℝ) (par 0) (par 1) d χ w
          (phaseWithRoot (par 0) u h R lam ε w (curvedRoot (par 0) (par 1) χ w))
        Raw tagW w = d8RowMul (Raw tagE w) (1+Δ) ∧
        Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          1 (probe true v) src s)) lProbe (𝓝 (Raw tagW w)) ∧
        Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          (-1) (probe false v) src s)) lProbe (𝓝 (Raw tagE w))) := by
  filter_upwards [firstMode_signed_saddle_middle_bank_receipts_eventually
    probe hProbe J Sad U Lw he heSmall hbudget hTip hsu hsl hrl hU hL hSmall hdlo hdhi
    hDepth hρ c hTube hRad hCont HS hd hu hh hR hS hCross ha hb₂ hDegree hCentralL hCentralU
    hI marks] with T hT
  intro right splice child n Y hSort h0 hlo hhi G χ D src A C B P bandOf hBand rows ord
    hLabels hCoords inv hContact lb ub hFrag hEnd
  have hInv (i : Fin (n+1)) (e : Fin (P.m i)) (he : P.label i e = Sum.inl src)
      (t : ℝ) (ht : t ∈ Ioo (Y i.castSucc) (Y i.succ)) :
      A.point (inv i e t) = cartPoint (P.X i e.castSucc.succ t) t ∧ inv i e t ∈ A.support ∧
        HasDerivAt A.point (A.tangent (inv i e t)) (inv i e t) ∧
        P.X₁ i e.castSucc.succ t = (A.tangent (inv i e t)).re / (A.tangent (inv i e t)).im ∧
        (A.tangent (inv i e t)).im ≠ 0 := by
    obtain ⟨_,hJet,_,hCoord,hSupp⟩ := hFrag i e src he
    obtain ⟨hOpen,_,hPoint,hSlope,hVel⟩ := hCoord t ht
    exact ⟨hPoint,(hSupp t ht).1,hJet _ hOpen,hSlope,hVel⟩
  have hLast : d8StoppedNativeHeightEndpoint G.E G.N G.R src =
      (G.R right (Sum.inr splice)).length := by rfl
  have hLastMark := (hEnd src).2
  rw [hLast] at hLastMark
  exact hT right splice child Y hSort h0 hlo hhi P bandOf hBand rows ord hLabels hCoords inv
    hContact hInv (hEnd src).1 hLastMark

end
end Nuttall.DeficitII
