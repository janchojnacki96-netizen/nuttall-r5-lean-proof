import Nuttall.DeficitIIFirstModeActualSquareNativeMiddleSignedProbes
import Nuttall.DeficitIIFirstModeSquareRowsExactHeights
import Nuttall.DeficitIIFirstModeSquareNativePointOwnEdgeInverse
import Nuttall.DeficitIIFirstModeSquareUnmarkedHeightBand

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance
open scoped ComplexConjugate
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Both ordinary banks of an exact middle/splice square edge give the physical signed normal probes. -/
theorem firstMode_actual_middle_source_signed_probes_on_square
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
      let ell := upperVerticalGConstant (par 0) u h R lam ε
      let H := firstModeStoppedH G q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell
      let Raw := firstModeLipRawRow q p (par 0) (par 1) u h R lam d ε χ c ell
      let tagW := if right then some false else none
      let tagE := if right then none else some true
      ∀ s ∈ A.support, let w := A.point s
        w.im ∈ Ioo (-T) T → w.re ∈ Ioo (-T) T → w.im ∉ marks →
        let Δ := firstModeLensDelta (q:ℝ) (par 0) (par 1) d χ w
          (phaseWithRoot (par 0) u h R lam ε w (curvedRoot (par 0) (par 1) χ w))
        Raw tagW w = d8RowMul (Raw tagE w) (1+Δ) ∧
        Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          1 (probe true v) src s)) lProbe (𝓝 (Raw tagW w)) ∧
        Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          (-1) (probe false v) src s)) lProbe (𝓝 (Raw tagE w)) := by
  intro G χ D src A C B P bandOf hBand rows ord hLabels hCoords inv hContact hInv
    hEndL hEndR ell H Raw tagW tagE s hs w hy hx hReg Δ
  obtain ⟨i,hi⟩ := firstMode_square_unmarked_height_in_some_band marks Y bandOf hBand hy hReg
  obtain ⟨e,hLabel,hw,hinv⟩ := firstMode_square_native_point_recovers_own_edge_and_inverse
    G.E G.N G.R D G.Q.C₁ (par 1) χ (marks : Set ℝ) Y T P B bandOf hBand rows ord hLabels
    (fun i e t => (hCoords i e t).1) i src (inv i) hContact
    (fun e he t ht => ⟨(hInv i e he t ht).1,(hInv i e he t ht).2.1⟩) s hs hi hReg hx
  obtain ⟨rows',ord',hLabel',hX'⟩ := firstMode_square_rows_reindex_exact_heights C
    (congrArg Prod.fst (hBand i)) (congrArg Prod.snd (hBand i))
    (P.label i) (fun e => P.X i e.castSucc.succ) (fun e => P.X₁ i e.castSucc.succ)
    (fun e => P.X₂ i e.castSucc.succ) (rows (bandOf i)) (ord i) (hLabels i) (hCoords i)
  have hc : A.support = Icc 0 (G.R right (Sum.inr splice)).length :=
    ((G.R right (Sum.inr splice)).chart child).support
  have hsI : s ∈ Ioo 0 (G.R right (Sum.inr splice)).length := by
    have Hs : s ∈ Icc 0 (G.R right (Sum.inr splice)).length := by
      rwa [← hc]
    refine ⟨lt_of_le_of_ne Hs.1 ?_,lt_of_le_of_ne Hs.2 ?_⟩
    · intro he
      apply hReg
      change (A.point s).im ∈ marks
      rwa [←he]
    · intro he
      apply hReg
      change (A.point s).im ∈ marks
      rwa [he]
  have hI' := (hInv i e hLabel w.im hi).2.2
  rw [hinv] at hI'
  obtain ⟨ho,hJump,hBank⟩ := firstMode_actual_square_native_middle_signed_probes
    (q:=q) (h:=h) (R:=R) (lam:=lam) probe hProbe J hDepth hρ c hTube hRad hCont HS hd hu hI
    right splice child P i e hSort h0 hlo hhi rows' ord' hLabel (hLabel' e)
    (fun t => (hX' e t).1) s hsI (fun t ht => hc.symm ▸ ht) hI'.1 w.im hi hw.symm hI'.2.1 hI'.2.2
  have turn (g : ν → D8Row) (v : D8Row)
      (hv : ∀ k : Fin 2, Tendsto (fun t => (g t).ofLp k) lProbe (𝓝 (v.ofLp k))) :
      Tendsto g lProbe (𝓝 v) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hv)
  refine ⟨hJump,turn _ _ (fun k => ?_),turn _ _ (fun k => ?_)⟩
  · simpa only [d10StoppedProbe,d10StoppedOrientation,openedLipPhysicalNormal,mul_one]
      using (hBank k).1
  · simpa only [d10StoppedProbe,d10StoppedOrientation,openedLipPhysicalNormal,mul_neg_one]
      using (hBank k).2

end
end Nuttall.DeficitII
