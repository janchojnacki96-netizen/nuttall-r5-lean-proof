import Nuttall.DeficitIIFirstModeUpperCircleLocalDispatch
import Nuttall.DeficitIIFirstModeAiryCircleRowJump
import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows
import Nuttall.DeficitIAiryActualSelectedCircleP

namespace Nuttall.DeficitII

open Complex Set Filter Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix BigOperators

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both literal ordinary row banks on the
    regular right half of the upper circle.

    West = inner, east = outer.
    Both rows use the same local S.

    The jump is exactly the B17 jump, with
    its original orientation Boolean. -/
theorem firstMode_upper_right_circle_ordinary_banks
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (C : Chart G.Q (G.E true).chart.tip
      (G.F true) F₁ F₂
      (G.E true).chart.Z Z₁ 1)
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
      ‖(G.E true).chart.tip-
        (G.E false).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (arc : Fin 24)
    (hParent :
      src.1=Sum.inl (true,Sum.inl arc))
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
    (hRight : (G.E true).chart.tip.re<w.re)
    (hLo : w.im≠
      (G.E true).chart.tip.im-(G.E true).ρ)
    (hHi : w.im≠
      (G.E true).chart.tip.im+(G.E true).ρ)
    (hCut : w∉curvedCut b χ) :

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    let S := fun z =>
      firstModeLensRow
        (endpointCircleLensRegion true (G.F true z))
        q p a b u h R lam d ε χ c ell z

    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PU z)⁻¹)

    let Hout := fun z =>
      WithLp.toLp 2
        (S z ᵥ* firstModeOuterModelInv a b d χ z)

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    ContinuousAt S w →

    ContinuousAt PU w →

    IsUnit (PU w) →

    Tendsto H
      (𝓝[{z : ℂ | z.re<X z.im}] w)
      (𝓝 ((Hin w).ofLp)) ∧

    Tendsto H
      (𝓝[{z : ℂ | X z.im<z.re}] w)
      (𝓝 ((Hout w).ofLp)) ∧

    (∀ reverse : Bool,

      let Δ := firstModeStoppedCircleJump
        G q a b u h R lam d ε χ
        true reverse w-1

      (if reverse then Hin w else Hout w) =
        d8RowMul
          (if reverse then Hout w else Hin w)
          (1+Δ)) := by

  classical
  intro ell φ PU S Hin Hout H hS hPU hUnit

  -- Actual native circle, not a new curve.

  have hSphere :=
    actual_stopped_atlas_native_circle_row_sphere
      G.E G.N G.R src true arc hParent X hRow

  have hwCart : cartPoint (X w.im) w.im=w := by
    apply Complex.ext
    · rw [cartPoint_re,←hAt]
    · exact cartPoint_im _ _

  have hw₀ := hSphere w.im hwY
  rw [hwCart] at hw₀

  have hw :
      ‖w-(G.E true).chart.tip‖=ε^8 :=
    hw₀.trans (hRad true)

  have hNear :
      ∀ᶠ y : ℝ in 𝓝 w.im,
        ‖cartPoint (X y) y-
          (G.E true).chart.tip‖=(G.E true).ρ := by
    filter_upwards [Ioo_mem_nhds hwY.1 hwY.2]
      with y hy
    exact hSphere y hy

  -- B60: exact ambient dispatch.

  have hDispatch :=
    firstMode_upper_circle_local_dispatch
      (q:=q) (p:=p) (a:=a) (b:=b)
      (u:=u) (h:=h) (R:=R) (lam:=lam)
      (d:=d) (ε:=ε)
      G χ c C hρ hRad hρR hWidth
      hLower hUpper hOrder hSeparate
      hUC hClip hw

  change firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c ell
    =ᶠ[𝓝 w] (fun z =>
      if ‖z-(G.E true).chart.tip‖<ε^8
      then Hin z else Hout z) at hDispatch

  -- Part I: strict sorted sides.

  have hSides :=
    actual_circle_sorted_graph_strict_sides
      G.E true X (G.E true).ρ_pos
      hX hAt hw₀ hLo hHi hNear

  simp only [if_pos hRight,hRad true] at hSides

  -- Continuity of the literal inverse matrices.

  have hDet : (PU w).det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero

  have hPi : ContinuousAt (fun z => (PU z)⁻¹) w :=
    (physical_matrix_inverse_continuousAt hDet).tendsto.comp
      hPU.tendsto

  have hNi :
      ContinuousAt (firstModeOuterModelInv a b d χ) w := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    exact
      (firstModeOuterModelInv_analyticAt_signed
        HS hCut i j).continuousAt

  have hProd (M : ℂ → Mat)
      (hM : ContinuousAt M w) :
      ContinuousAt (fun z => S z ᵥ* M z) w := by

    apply tendsto_pi_nhds.mpr
    intro k

    simp only [Matrix.vecMul_apply_eq_sum,
      Fin.sum_univ_two]

    have hs := tendsto_pi_nhds.mp hS.tendsto
    have hm := tendsto_pi_nhds.mp hM.tendsto

    exact
      ((hs 0).mul ((tendsto_pi_nhds.mp (hm 0)) k)).add
      ((hs 1).mul ((tendsto_pi_nhds.mp (hm 1)) k))

  have hInC :
      ContinuousAt (fun z => (Hin z).ofLp) w :=
    hProd _ hPi

  have hOutC :
      ContinuousAt (fun z => (Hout z).ofLp) w :=
    hProd _ hNi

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

  -- B17: the exact same matching matrix.

  obtain ⟨PV,hPV⟩ := hUnit

  have hPVinv :
      (↑PV⁻¹ : Mat)=(PU w)⁻¹ := by
    rw [Matrix.coe_units_inv,hPV]

  have hMatch :
      firstModeStoppedCircleMatching
        G q a b u h R lam d ε χ true w =
        (PV:Mat)*firstModeOuterModelInv a b d χ w := by

    change PU w*firstModeOuterModelInv a b d χ w=_
    rw [hPV]

  intro reverse
  dsimp only

  have hj :=
    firstModeCircle_commonS_D9_jump
      (firstModeOuterUnit a b d χ w)
      PV (S w) reverse

  dsimp only at hj

  simpa only [
    Hin,Hout,
    firstModeStoppedCircleJump,hMatch,
    hPVinv,firstModeOuterUnit_inverse]
    using hj

end
end Nuttall.DeficitII
