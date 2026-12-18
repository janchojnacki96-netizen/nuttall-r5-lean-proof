import Nuttall.DeficitIIFirstModeActualSquareNativeMiddleSignedProbes
import Nuttall.DeficitIIFirstModeExactTrimReceiptFromHeight

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance
open scoped Topology Matrix Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- The actual middle and splice raw rows give the local signed receipt on the
same trimmed native edge used for the physical square integral. -/
theorem firstMode_square_middle_local_probe_receipt_of_inverse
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
    {n : ℕ} {Y : Fin (n+2) → ℝ} {T₀ : ℝ} {carrier : Set ℂ}
    (P : D8StoppedSquareBandCoordinates J.contour.E J.contour.N J.contour.R Y T₀ carrier)
    (band : Fin (n+1)) (edge : Fin (P.m band))
    (hSort : StrictMono Y)
    (h0 : (0:ℝ)∈Set.range Y)
    (hlo : d8ActualStoppedLensSeam J.contour.E Q false∈Set.range Y)
    (hhi : d8ActualStoppedLensSeam J.contour.E Q true∈Set.range Y) :
    let G := J.contour
    let χ := supportCut par X
    let D := fun tip => (J.frame tip).D
    let src : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let T := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ (par 1) χ
    ∀ (rows : ∀ p : D8AugmentedHeightParent G.E G.N G.R,
      D8HeightBandArcRows (T p) (Y band.castSucc) (Y band.succ))
      (ord : Fin (P.m band) ≃ (Sigma fun p : D8AugmentedHeightParent G.E G.N G.R => Fin (rows p).count)),
      P.label band edge = Sum.inl src →
      P.label band edge = (ord edge).1 →
      (∀ t, P.X band edge.castSucc.succ t = (rows (ord edge).1).X (ord edge).2 t) →
      let Xedge := P.X band edge.castSucc.succ
      let ell := upperVerticalGConstant (par 0) u h R lam ε
      let H := firstModeStoppedH G q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell
      let Raw := firstModeLipRawRow q p (par 0) (par 1) u h R lam d ε χ c ell
      let tagW := if right then some false else none
      let tagE := if right then none else some true
      let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) src
      ∀ (inv : ℝ → ℝ) {l r α β : ℝ},
      Y band.castSucc < α → α ≤ β → β < Y band.succ →
      Icc l r ⊆ A.support →
      (StrictMonoOn (fun s => (A.point s).im) (Icc l r) ∨
        StrictAntiOn (fun s => (A.point s).im) (Icc l r)) →
      (∀ s ∈ Ioo l r, HasDerivAt A.point (A.tangent s) s) →
      (∀ y ∈ Ioo (Y band.castSucc) (Y band.succ),
        inv y ∈ Ioo l r ∧ (A.point (inv y)).im = y ∧
        A.point (inv y) = cartPoint (Xedge y) y ∧ inv y ∈ A.support ∧
        P.X₁ band edge.castSucc.succ y =
          (A.tangent (inv y)).re / (A.tangent (inv y)).im ∧
        (A.tangent (inv y)).im ≠ 0) →
      let Hp := fun s => Raw tagW (A.point s)
      let Hm := fun s => Raw tagE (A.point s)
      let Δ := fun s =>
        let w := A.point s
        firstModeLensDelta (q:ℝ) (par 0) (par 1) d χ w
          (phaseWithRoot (par 0) u h R lam ε w (curvedRoot (par 0) (par 1) χ w))
      let o := d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction) src.1
      let S₀ := uIoc (min (inv α) (inv β)) (max (inv α) (inv β))
      o ≠ 0 ∧
      (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S₀ →
        Hp s = d8RowMul (Hm s) (1 + Δ s)) ∧
      (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S₀ → ∀ k : Fin 2,
        Tendsto (fun v => (H (openedLipPhysicalNormal (A.point s) (A.tangent s)
          o (probe true v))).ofLp k) lProbe (𝓝 ((Hp s).ofLp k)) ∧
        Tendsto (fun v => (H (openedLipPhysicalNormal (A.point s) (A.tangent s)
          (-o) (probe false v))).ofLp k) lProbe (𝓝 ((Hm s).ofLp k))) := by
  intro G χ D src T rows ord hNative hLabel hX Xedge ell H Raw tagW tagE
    A inv l r α β hα hαβ hβ hSS hMono hJet hInv Hp Hm Δ o S₀
  have ho : o = 1 := rfl
  have ho' : o ≠ 0 := by rw [ho]; exact one_ne_zero
  apply native_trim_local_probe_receipt_of_height_banks probe H A.point A.tangent
    Xedge inv A.support Hp Hm Δ hα hαβ hβ ho' hMono
  · intro y hy
    obtain ⟨hs, hY, hP, hS, _, _⟩ := hInv y hy
    exact ⟨hs, hY, hP, hS⟩
  · intro y hy
    obtain ⟨hs, _, hP, _, hSlope, hNe⟩ := hInv y hy
    exact (firstMode_actual_square_native_middle_signed_probes (q:=q) (h:=h) (R:=R) (lam:=lam)
      probe hProbe J hDepth hρ c hTube hRad hCont HS hd hu hI right splice child P band edge
      hSort h0 hlo hhi rows ord hNative hLabel hX (inv y) hs hSS (hJet _ hs) y hy hP hSlope hNe).2

end
end Nuttall.DeficitII
