import Nuttall.DeficitIIFirstModeLowerCircleLocalDispatch
import Nuttall.DeficitIIFirstModeUpperRightCircleBanks

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix BigOperators ComplexConjugate

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Literal ordinary banks on the regular right
    half of the actual LOWER Airy circle.

    Only the parametrix is reflected.
    The lower S retains the original c and ell.
    West = inner, east = outer. -/
theorem firstMode_lower_right_circle_ordinary_banks
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hd : 0<d) (hu : 0<u)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (C : Chart G.Q (G.E false).chart.tip
      (G.F false) F₁ F₂
      (G.E false).chart.Z Z₁ (-1))
    (hρ : 0<ε^8)
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hρR : ε^8<G.Q.R)
    (hWidth : ε^8<d8AxisFixedWidth G.Q)
    (hLower :
      (G.E false).chart.tip.im≤
        ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper :
      ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im≤
        (G.E true).chart.tip.im)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (hSeparate : 2*ε^8<
      ‖(G.E false).chart.tip-
        (G.E true).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (arc : Fin 24)
    (hParent :
      src.1=Sum.inl (false,Sum.inl arc))
    (X : ℝ → ℝ)
    {lo hi : ℝ}
    (hRow : ∀ y∈Ioo lo hi,
      cartPoint (X y) y∈
        (CauchyPhysicalNativeCells.physicalSource
          (d8StoppedArcParents G.E G.N G.R)
          src).closedSource)
    {w : ℂ}
    (hwY : w.im∈Ioo lo hi)
    (hX : ContinuousAt X w.im)
    (hAt : w.re=X w.im)
    (hRight : (G.E false).chart.tip.re<w.re)
    (hLo : w.im≠
      (G.E false).chart.tip.im-(G.E false).ρ)
    (hHi : w.im≠
      (G.E false).chart.tip.im+(G.E false).ρ)
    (hSrc : w∉range (physicalMomentPoint a b χ))
    (hIm : w.im≠0)
    (hDom : w∈firstModeLogDomain d)
    (hSlit : G.F false w∈slitPlane)
    (hPos : (G.F false w).arg≠2*Real.pi/3)
    (hNeg : (G.F false w).arg≠ -(2*Real.pi/3)) :

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    let PL := lowerParametrixReflection PU

    let S := fun z =>
      firstModeLensRow
        (endpointCircleLensRegion false (G.F false z))
        q p a b u h R lam d ε χ c ell z

    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PL z)⁻¹)

    let Hout := fun z =>
      WithLp.toLp 2
        (S z ᵥ* firstModeOuterModelInv a b d χ z)

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    ContinuousAt PU (conj w) →
    IsUnit (PU (conj w)) →

    Tendsto H
      (𝓝[{z : ℂ | z.re<X z.im}] w)
      (𝓝 ((Hin w).ofLp)) ∧

    Tendsto H
      (𝓝[{z : ℂ | X z.im<z.re}] w)
      (𝓝 ((Hout w).ofLp)) ∧

    (∀ reverse : Bool,
      let Δ := firstModeStoppedCircleJump
        G q a b u h R lam d ε χ
        false reverse w-1
      (if reverse then Hin w else Hout w) =
        d8RowMul
          (if reverse then Hout w else Hin w)
          (1+Δ)) := by

  classical
  intro ell φ PU PL S Hin Hout H hPU hUnit

  -- Actual lower native circle.

  have hSphere :=
    actual_stopped_atlas_native_circle_row_sphere
      G.E G.N G.R src false arc hParent X hRow

  have hwCart : cartPoint (X w.im) w.im=w := by
    apply Complex.ext
    · rw [cartPoint_re,←hAt]
    · exact cartPoint_im _ _

  have hw₀ := hSphere w.im hwY
  rw [hwCart] at hw₀

  have hw : ‖w-(G.E false).chart.tip‖=ε^8 :=
    hw₀.trans (hRad false)

  have hwR :
      w∈closedBall (G.E false).chart.tip G.Q.R := by
    rw [mem_closedBall,dist_eq_norm,hw]
    exact hρR.le

  have hNear :
      ∀ᶠ y : ℝ in 𝓝 w.im,
        ‖cartPoint (X y) y-
          (G.E false).chart.tip‖=(G.E false).ρ :=
    by
      have hn : ∀ᶠ y : ℝ in 𝓝 w.im, y ∈ Ioo lo hi :=
        Ioo_mem_nhds hwY.1 hwY.2
      filter_upwards [hn] with y hy
      exact hSphere y hy

  -- The genuine lower selector is locally fixed.
  -- No reflection of the source row.

  have hArg :
      ContinuousAt (fun z => (G.F false z).arg) w :=
    (Complex.continuousAt_arg hSlit).comp
      (C.forward w hwR).1.continuousAt

  have hTag :=
    endpointCircleLensRegion_eventually_const
      false hArg hPos hNeg

  let tag := endpointCircleLensRegion false (G.F false w)

  have hS : ContinuousAt S w := by
    apply continuousAt_pi.2
    intro j
    have hFixed :=
      firstMode_fixed_lensRow_analyticAt
        (q:=q) (h:=h) (R:=R)
        (lam:=lam) (ε:=ε)
        HS hd hu c ell tag hI
        hSrc hIm (Or.inr hDom) j

    apply hFixed.continuousAt.congr
    filter_upwards [hTag] with z hz
    change firstModeLensRow tag
      q p a b u h R lam d ε χ c ell z j = S z j
    unfold S
    rw [hz]

  -- Reflect ONLY the actual upper parametrix.

  have hMap : Continuous (fun M : Mat => M.map conj) :=
    continuous_id.matrix_map Complex.continuous_conj

  have hPL : ContinuousAt PL w := by
    exact hMap.continuousAt.comp
      (hPU.comp Complex.continuous_conj.continuousAt)

  have hUnitL : IsUnit (PL w) := by
    obtain ⟨PV,hPV⟩ := hUnit
    refine ⟨d7ReflectionUnit false PV,?_⟩
    rw [d7ReflectionUnit_val,hPV]
    simp [PL,lowerParametrixReflection,
      d7Reflection,d7ReflectionGauge,d7EntryConj]

  have hPi : ContinuousAt (fun z => (PL z)⁻¹) w := by
    have hInv := physical_matrix_inverse_continuousAt
      (((Matrix.isUnit_iff_isUnit_det _).1 hUnitL).ne_zero)
    exact hInv.comp hPL

  have hCut : w∉curvedCut b χ := by
    intro he
    apply hSrc
    rw [physicalMomentPoint_range_eq
      ⟨HS.graph.left_end,HS.graph.right_end⟩]
    exact Or.inl he

  have hNi :
      ContinuousAt (firstModeOuterModelInv a b d χ) w := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    exact (firstModeOuterModelInv_analyticAt_signed
      HS hCut i j).continuousAt

  have hProd (M : ℂ→Mat) (hM : ContinuousAt M w) :
      ContinuousAt (fun z => S z ᵥ* M z) w := by
    apply tendsto_pi_nhds.mpr
    intro k
    simp only [Matrix.vecMul_apply_eq_sum,Fin.sum_univ_two]
    have hs := tendsto_pi_nhds.mp hS.tendsto
    have hm := tendsto_pi_nhds.mp hM.tendsto
    exact
      ((hs 0).mul ((tendsto_pi_nhds.mp (hm 0)) k)).add
      ((hs 1).mul ((tendsto_pi_nhds.mp (hm 1)) k))

  have hInC : ContinuousAt (fun z => (Hin z).ofLp) w :=
    hProd _ hPi

  have hOutC : ContinuousAt (fun z => (Hout z).ofLp) w :=
    hProd _ hNi

  -- B64: actual ambient dispatch.

  have hDispatch :=
    firstMode_lower_circle_local_dispatch
      (q:=q) (p:=p) (a:=a) (b:=b)
      (u:=u) (h:=h) (R:=R) (lam:=lam)
      (d:=d) (ε:=ε)
      G χ c C hρ hRad hρR hWidth
      hLower hUpper hOrder hSeparate hUC hClip hw

  change firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c ell
    =ᶠ[𝓝 w] (fun z =>
      if ‖z-(G.E false).chart.tip‖<ε^8
      then Hin z else Hout z) at hDispatch

  have hSides :=
    actual_circle_sorted_graph_strict_sides
      G.E false X (G.E false).ρ_pos
      hX hAt hw₀ hLo hHi hNear

  simp only [if_pos hRight,hRad false] at hSides

  let west := 𝓝[{z : ℂ | z.re<X z.im}] w
  let east := 𝓝[{z : ℂ | X z.im<z.re}] w

  have hWEq :
      (fun z => (Hin z).ofLp) =ᶠ[west] H := by
    filter_upwards [
      hDispatch.filter_mono
        (show west≤𝓝 w from nhdsWithin_le_nhds),
      hSides.filter_mono
        (show west≤𝓝 w from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in west,z.re<X z.im)]
      with z he hz hs
    change (Hin z).ofLp=
      (firstModeStoppedH
        G q p a b u h R lam d ε (ε^8)
        χ c ell z).ofLp
    rw [he,if_pos (hz.1.mpr hs)]

  have hEEq :
      (fun z => (Hout z).ofLp) =ᶠ[east] H := by
    filter_upwards [
      hDispatch.filter_mono
        (show east≤𝓝 w from nhdsWithin_le_nhds),
      hSides.filter_mono
        (show east≤𝓝 w from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in east,X z.im<z.re)]
      with z he hz hs
    change (Hout z).ofLp=
      (firstModeStoppedH
        G q p a b u h R lam d ε (ε^8)
        χ c ell z).ofLp
    rw [he,if_neg (not_lt_of_gt (hz.2.mpr hs))]

  refine ⟨
    (hInC.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hWEq,
    (hOutC.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hEEq,
    ?_⟩

  -- B17: literal LOWER matching matrix.

  obtain ⟨PV,hPV⟩ := hUnitL

  have hPVinv : (↑PV⁻¹ : Mat)=(PL w)⁻¹ := by
    rw [Matrix.coe_units_inv,hPV]

  have hMatch :
      firstModeStoppedCircleMatching
        G q a b u h R lam d ε χ false w =
        (PV:Mat)*firstModeOuterModelInv a b d χ w := by
    change PL w*firstModeOuterModelInv a b d χ w=_
    rw [hPV]

  intro reverse
  dsimp only

  have hj :=
    firstModeCircle_commonS_D9_jump
      (firstModeOuterUnit a b d χ w)
      PV (S w) reverse

  dsimp only at hj

  simpa only [
    Hin,Hout,firstModeStoppedCircleJump,
    hMatch,hPVinv,firstModeOuterUnit_inverse]
    using hj

end
end Nuttall.DeficitII
