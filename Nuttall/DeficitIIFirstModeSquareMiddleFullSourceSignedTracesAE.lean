import Nuttall.DeficitIIFirstModeSquareMiddleFullSourceSignedTraces

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance
open scoped ComplexConjugate
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- On one realized square, both full-source middle or splice banks have the literal signed jump and normal limits almost everywhere. Only the finite calendar pullback is discarded. -/
theorem firstMode_actual_middle_full_source_signed_probes_ae
    {ν : Type*} {lProbe : Filter ν}
    (probe : Bool→ν→ℝ) (hProbe : ∀ t, Tendsto (probe t) lProbe (𝓝[>] (0:ℝ)))
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    (hDepth : Q.V*Q.S ≤ par 1) (hρ : ε^8 ∈ Ioc 0 Q.ρmax)
    {q p : ℕ} {u h R lam d Xr L η B₀ K S : ℝ} {W : Set ℂ}
    (c : Fin p → ℂ)
    (hTube : (max (Q.c₁/Q.m) 1)*(ε^8) < S)
    (hRad : ∀ tip, (J.contour.E tip).ρ < Q.my*Q.t₀)
    (hCont : ∀ y∈Ioo (-(par 1)) (par 1), ContinuousAt (supportCut par X) y)
    (HS : SzegoLocalTubeData (par 0) (par 1) Xr L η B₀ K (supportCut par X)
      (deriv (supportCut par X)) (firstModeLog d)
      (physicalCutTube (curvedCut (par 1) (supportCut par X)) S) (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p (par 0) (par 1) d ε (supportCut par X) c))
    (right : Bool) (splice : Option Bool)
    (child : Fin (J.contour.R right (Sum.inr splice)).cells.count)
    {n : ℕ} (Y : Fin (n+2) → ℝ) (T : ℝ)
    (marks : Finset ℝ) (hSort : StrictMono Y)
    (h0 : (0:ℝ) ∈ Set.range Y)
    (hlo : d8ActualStoppedLensSeam J.contour.E Q false ∈ Set.range Y)
    (hhi : d8ActualStoppedLensSeam J.contour.E Q true ∈ Set.range Y) :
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
      (∀ i e, P.label i e = Sum.inl src → ∀ t ∈ Ioo (Y i.castSucc) (Y i.succ),
        A.point (inv i e t) = cartPoint (P.X i e.castSucc.succ t) t ∧ inv i e t ∈ A.support ∧
        HasDerivAt A.point (A.tangent (inv i e t)) (inv i e t) ∧
        P.X₁ i e.castSucc.succ t = (A.tangent (inv i e t)).re / (A.tangent (inv i e t)).im ∧
        (A.tangent (inv i e t)).im ≠ 0) →
      (A.point 0).im ∈ marks →
      (A.point (G.R right (Sum.inr splice)).length).im ∈ marks →
      (A.support ∩ (fun s => (A.point s).im) ⁻¹' (marks : Set ℝ)).Finite →
      (∀ s ∈ A.support, (A.point s).im ∈ Ioo (-T) T ∧ (A.point s).re ∈ Ioo (-T) T) →
      let ell := upperVerticalGConstant (par 0) u h R lam ε
      let H := firstModeStoppedH G q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell
      let Raw := firstModeLipRawRow q p (par 0) (par 1) u h R lam d ε χ c ell
      let tagW := if right then some false else none
      let tagE := if right then none else some true
      ∀ᵐ s ∂(volume : Measure ℝ).restrict A.support, let w := A.point s
        let Δ := firstModeLensDelta (q:ℝ) (par 0) (par 1) d χ w
          (phaseWithRoot (par 0) u h R lam ε w (curvedRoot (par 0) (par 1) χ w))
        Raw tagW w = d8RowMul (Raw tagE w) (1+Δ) ∧
        Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          1 (probe true v) src s)) lProbe (𝓝 (Raw tagW w)) ∧
        Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          (-1) (probe false v) src s)) lProbe (𝓝 (Raw tagE w)) := by
  intro G χ D src A C B P bandOf hBand rows ord hLabels hCoords inv hContact hInv
    hEndL hEndR hFinite hInside ell H Raw tagW tagE
  let bad := A.support ∩ (fun s => (A.point s).im) ⁻¹' (marks : Set ℝ)
  have hZero : (volume : Measure ℝ) bad = 0 := by
    first | exact hFinite.measure_zero _ | exact hFinite.countable.measure_zero _
  have hAway₀ : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ bad := by
    rw [ae_iff]
    have heq : {a : ℝ | a ∈ bad} = bad := Set.ext (fun _ => Iff.rfl)
    simpa only [not_not,heq] using hZero
  have hAway : ∀ᵐ s ∂(volume : Measure ℝ).restrict A.support, s ∉ bad :=
    (ae_restrict_iff' A.support_measurable).mpr (hAway₀.mono fun _ h _ => h)
  filter_upwards [ae_restrict_mem A.support_measurable,hAway] with s hs hNot
  have hReg : (A.point s).im ∉ marks := fun hm => hNot ⟨hs,hm⟩
  exact firstMode_actual_middle_source_signed_probes_on_square
    (q:=q) (h:=h) (R:=R) (lam:=lam) probe hProbe J hDepth hρ c hTube hRad hCont HS hd hu hI
    right splice child Y T marks hSort h0 hlo hhi P bandOf hBand rows ord hLabels hCoords inv
    hContact hInv hEndL hEndR s hs (hInside s hs).1 (hInside s hs).2 hReg

end
end Nuttall.DeficitII
