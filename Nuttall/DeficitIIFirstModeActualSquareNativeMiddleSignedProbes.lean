import Nuttall.DeficitIIFirstModeActualSquareNativeMiddleOrdinary
import Nuttall.DeficitIIFirstModeNativeMiddleFlux
import Nuttall.DeficitIActualStoppedNativeSortedNormalSideFilter

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Both ordinary banks of an exact middle/splice square edge give the physical signed normal probes. -/
theorem firstMode_actual_square_native_middle_signed_probes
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
      ∀ (s : ℝ) {l r : ℝ}, s∈Ioo l r →
      Icc l r⊆A.support →
      HasDerivAt A.point (A.tangent s) s →
      ∀ y∈Ioo (Y band.castSucc) (Y band.succ),
      A.point s=cartPoint (Xedge y) y →
      P.X₁ band edge.castSucc.succ y=(A.tangent s).re/(A.tangent s).im →
      (A.tangent s).im≠0 →
      let w := A.point s
      let Δ := firstModeLensDelta (q:ℝ) (par 0) (par 1) d χ w
          (phaseWithRoot (par 0) u h R lam ε w (curvedRoot (par 0) (par 1) χ w))
      let o := d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction) src.1
      o=1 ∧ Raw tagW w=d8RowMul (Raw tagE w) (1+Δ) ∧
      ∀ k : Fin 2,
        Tendsto (fun v => (H (openedLipPhysicalNormal w (A.tangent s) o (probe true v))).ofLp k)
          lProbe (𝓝 ((Raw tagW w).ofLp k)) ∧
        Tendsto (fun v => (H (openedLipPhysicalNormal w (A.tangent s) (-o) (probe false v))).ofLp k)
          lProbe (𝓝 ((Raw tagE w).ofLp k)) := by
  intro G χ D src T rows ord hNative hLabel hX Xedge ell H Raw tagW tagE
    A s l r hs hSS hJet y hy hPoint hSlope hNe w Δ o
  have hCell : CauchyNativeParentArcCell
      A (G.R right (Sum.inr splice)).parentPoint (G.R right (Sum.inr splice)).parentTangent
      (G.R right (Sum.inr splice)).parentLength ((G.R right (Sum.inr splice)).start child)
      (G.R right (Sum.inr splice)).curvature (G.R right (Sum.inr splice)).length :=
    (G.R right (Sum.inr splice)).chart child
  have hMono : StrictMonoOn (fun t => (A.point t).im) (Icc l r) :=
    (native_height_child_strictMono (J.heights right splice) hCell).mono hSS
  have hDY : HasDerivAt (fun t => (A.point t).im) (A.tangent s).im s := by
    simpa only [Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hJet
  have hNonneg : 0≤derivWithin (fun t => (A.point t).im) (Icc l r) s :=
    hMono.monotoneOn.derivWithin_nonneg
  rw [hDY.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (hs.1.trans hs.2) _
    (Ioo_subset_Icc_self hs))] at hNonneg
  have hPos : 0<(A.tangent s).im := lt_of_le_of_ne hNonneg (Ne.symm hNe)
  have ho : o=1 := rfl
  have hy₀ : (A.point s).im=y := by rw [hPoint,cartPoint_im]
  have hAt : (A.point s).re=Xedge (A.point s).im := by rw [hPoint,cartPoint_im,cartPoint_re]
  have hDX : HasDerivAt Xedge (P.X₁ band edge.castSucc.succ y) (A.point s).im := by
    rw [hy₀]
    exact (P.jets band edge.castSucc.succ y hy).1
  have hTan : (A.tangent s).re=P.X₁ band edge.castSucc.succ y*(A.tangent s).im :=
    ((eq_div_iff hNe).1 hSlope).symm
  have hWP : 0<o*(A.tangent s).im := by simpa only [ho,one_mul] using hPos
  have hEM : (-o)*(A.tangent s).im<0 := by rw [neg_mul]; exact neg_neg_of_pos hWP
  have hn := not_lt_of_ge hEM.le
  have hW := actual_stopped_native_sorted_normal_side_filter G.E G.N G.R src
    s o Xedge (P.X₁ band edge.castSucc.succ y) hAt hDX hTan hWP.ne'
  have hE := actual_stopped_native_sorted_normal_side_filter G.E G.N G.R src
    s (-o) Xedge (P.X₁ band edge.castSucc.succ y) hAt hDX hTan hEM.ne
  have hB := firstMode_actual_square_native_middle_ordinary (q:=q) (h:=h) (R:=R) (lam:=lam)
    J hDepth hρ c hTube hRad hCont HS hd hu hI right splice child P band edge hSort h0 hlo hhi
    rows ord hNative hLabel hX y hy
  have hw : w=cartPoint (Xedge y) y := hPoint
  refine ⟨ho,?_,?_⟩
  · simpa only [w,Δ,hPoint] using hB.1
  · intro k
    obtain ⟨hBW,hBE⟩ := hB.2 k
    change Tendsto _ _ (𝓝[{z : ℂ | if 0<o*(A.tangent s).im
      then z.re<Xedge z.im else Xedge z.im<z.re}] (A.point s)) at hW
    change Tendsto _ _ (𝓝[{z : ℂ | if 0<(-o)*(A.tangent s).im
      then z.re<Xedge z.im else Xedge z.im<z.re}] (A.point s)) at hE
    have hW' : Tendsto (openedLipPhysicalNormal w (A.tangent s) o)
        (𝓝[>] (0:ℝ)) (𝓝[{z : ℂ | z.re<Xedge z.im}] (cartPoint (Xedge y) y)) := by
      rw [← hw]
      simpa only [if_pos hWP] using hW
    have hE' : Tendsto (openedLipPhysicalNormal w (A.tangent s) (-o))
        (𝓝[>] (0:ℝ)) (𝓝[{z : ℂ | Xedge z.im<z.re}] (cartPoint (Xedge y) y)) := by
      rw [← hw]
      simpa only [if_neg hn] using hE
    constructor
    · simpa only [Function.comp_def,hw] using (hBW.comp hW').comp (hProbe true)
    · simpa only [Function.comp_def,hw] using (hBE.comp hE').comp (hProbe false)

end
end Nuttall.DeficitII
