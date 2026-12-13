import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitIIFirstModeLensJump
import Nuttall.DeficitIActualStoppedAtlasNativeMiddleRows
import Nuttall.DeficitIIGenericArtificialEdgeFlux
import Nuttall.DeficitIIGenericSortedFaceCompletion
import Nuttall.DeficitIActualAugmentedOrderedHeightBand

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.SzegoLocalTubeBound

open scoped Topology Matrix Interval

noncomputable section

set_option autoImplicit false

/-- Two ordinary banks of an actual sorted edge.

    Unlike B19cCommonBanks, their values need
    not coincide. -/
abbrev B55OrdinaryBanks
    {n : ℕ}
    (H : ℂ → ℂ)
    (X : Fin (n+2) → ℝ → ℝ)
    (i : Fin n) (α β : ℝ) : Prop :=
  ∀ y ∈ Icc α β, ∃ vW vE : ℂ,
    Tendsto H
      (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}]
        (cartPoint (X i.castSucc.succ y) y))
      (𝓝 vW) ∧
    Tendsto H
      (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}]
        (cartPoint (X i.castSucc.succ y) y))
      (𝓝 vE)

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Literal native middle/splice banks.

    The physical index, joined graph, selector,
    coefficient vector and first-mode weight
    are unchanged.

    B18 supplies the raw analytic branches.
    B15 supplies the exact signed jump. -/
theorem firstMode_native_middle_band_banks
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ}
    {U W : Set ℂ}
    {Lc : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ tip,
      PhysicalEndpointInverseCertificate
        (G.E tip).chart.tip (Lc tip)
        G.Q.R G.Q.S
        (dlo tip) (dhi tip) G.Q.K)
    (c : Fin p → ℂ) (k : Fin 2)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hd : 0<d) (hu : 0<u)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (src : D8StoppedArcIndex G.E G.N G.R)
    (right : Bool) (splice : Option Bool)
    (hParent :
      src.1=Sum.inr (right,Sum.inr splice))
    {stopL stopU : ℝ}
    {gL gc gU : ℝ → ℝ}
    {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers
      (G.N right)
      (G.E false).chart.Z
      (G.E true).chart.Z
      (ε^8) G.Q.c₁ G.Q.C₁
      stopL stopU
      (endpointLensUpper false right)
      (endpointLensUpper true right)
      gL gc gU lL rL u₀ u₁)
    (MD : D8LipMiddleData gL gc gU lL rL u₀ u₁)
    (hGraph :
      d8LipMiddleAbscissa rL u₀ gL gc gU =
        d8ActualStoppedLensMiddleAbscissa
          G.E G.Q (ε^8) χ right)
    {n : ℕ}
    (X : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i=Sum.inl src)
    {lo hi α β : ℝ}
    (hα : lo<α) (hβ : β<hi)
    (hRow : ∀ y∈Ioo lo hi,
      cartPoint (X i.castSucc.succ y) y∈
        d8AugmentedHeightParentCarrier
          G.E G.N G.R D G.Q.C₁ b χ (label i)) :

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp k

    let Raw :=
      firstModeLipRawRow
        q p a b u h R lam d ε χ c ell

    let rail :=
      d8ActualStoppedLensMiddleAbscissa
        G.E G.Q (ε^8) χ

    let mid := i.castSucc.succ

    let tagW := if right then some false else none
    let tagE := if right then none else some true

    (∀ y∈Icc α β,
      y∈Ioo (-b) b ∧ y≠0 ∧
      y∈Ioo
        (d8ActualStoppedLensSeam G.E G.Q false)
        (d8ActualStoppedLensSeam G.E G.Q true)) →

    (∀ y∈Icc α β,
      ContinuousAt (rail false) y ∧
      ContinuousAt (rail true) y ∧
      rail false y<χ y ∧ χ y<rail true y) →

    (∀ y∈Icc α β, ∀ tip,
      (G.E tip).ρ<
        ‖cartPoint (X mid y) y-
          (G.E tip).chart.tip‖) →

    (∀ y∈Icc α β,
      cartPoint (X mid y) y∈U) →

    ∀ y∈Icc α β,

      let w := cartPoint (X mid y) y

      let Δ := firstModeLensDelta
        (q:ℝ) a b d χ w
        (phaseWithRoot a u h R lam ε w
          (curvedRoot a b χ w))

      Tendsto H
        (𝓝[{z : ℂ | z.re<X mid z.im}] w)
        (𝓝 ((Raw tagW w).ofLp k)) ∧

      Tendsto H
        (𝓝[{z : ℂ | X mid z.im<z.re}] w)
        (𝓝 ((Raw tagE w).ofLp k)) ∧

      Raw tagW w =
        d8RowMul (Raw tagE w) (1+Δ) := by

  classical
  intro ell H Raw rail mid tagW tagE
    hRegular hRails hDisk hTube y hy w Δ

  have hy' : y∈Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  obtain ⟨hyI,hy₀,hSeam⟩ := hRegular y hy

  obtain ⟨hLC,hRC,hL,hR⟩ := hRails y hy

  -- Existing Part I identification of the
  -- actual refined native middle/splice row.

  have hNative (s : ℝ) (hs : s∈Ioo lo hi) :
      cartPoint (X mid s) s∈
        (CauchyPhysicalNativeCells.physicalSource
          (d8StoppedArcParents G.E G.N G.R)
          src).closedSource := by

    have he := hRow s hs
    rw [hLabel] at he
    exact he

  have hCoord :=
    actual_stopped_atlas_native_middle_row_coordinate
      G.E G.Q G.N G.R src right splice
      hParent N MD hGraph (X mid) hNative

  have hAt : X mid y=rail right y :=
    (hCoord y hy').2

  have hNear : X mid =ᶠ[𝓝 y] rail right := by
    filter_upwards [Ioo_mem_nhds hy'.1 hy'.2]
      with s hs
    exact (hCoord s hs).2

  -- Genuine old-source exclusion follows
  -- from strict separation of the actual rails.

  have hχne : χ y≠X mid y := by
    rw [hAt]
    cases right
    · exact hL.ne.symm
    · exact hR.ne

  have hOff :
      w∉range (physicalMomentPoint a b χ) := by

    rintro ⟨s,hs⟩

    have hsy : s=y := by
      simpa only [physicalMomentPoint_im,
        w,cartPoint_im] using
        congrArg Complex.im hs

    subst s

    have hre := congrArg Complex.re hs

    rw [physicalMomentPoint,if_pos hyI,
      cartPoint_re] at hre

    exact hχne
      (by simpa only [w,cartPoint_re] using hre)

  have hIm : w.im≠0 := by
    simpa only [w,cartPoint_im] using hy₀

  have hDom : w∈firstModeLogDomain d :=
    HS.tube_subset (hTube y hy)

  have hχC : ContinuousAt χ y :=
    (HS.graph.graph_cont y
      (Ioo_subset_Icc_self hyI)).continuousAt
        (Icc_mem_nhds hyI.1 hyI.2)

  -- B18: continuity of the actual raw branches,
  -- including their values on the native lip.

  have hRaw (tag : Option Bool) :
      ContinuousAt
        (fun z => (Raw tag z).ofLp k) w :=
    (firstModeLipRawRow_analyticAt_signed
      (q:=q) (h:=h) (R:=R) (lam:=lam)
      (ε:=ε) (V:=firstModeLogDomain d)
      HS hd hu c ell tag hI
      hOff hIm (Or.inr hDom) k).continuousAt

  let west :=
    𝓝[{z : ℂ | z.re<X mid z.im}] w

  let east :=
    𝓝[{z : ℂ | X mid z.im<z.re}] w

  let Y := openedGraphLipRegion
    (rail false) (rail true) χ

  have him : Tendsto Complex.im (𝓝 w) (𝓝 y) := by
    simpa only [w,cartPoint_im] using
      (Complex.continuous_im.continuousAt.tendsto :
        Tendsto Complex.im (𝓝 w) (𝓝 w.im))

  have hre :
      Tendsto Complex.re (𝓝 w) (𝓝 (rail right y)) := by
    simpa only [w,cartPoint_re,hAt] using
      (Complex.continuous_re.continuousAt.tendsto :
        Tendsto Complex.re (𝓝 w) (𝓝 w.re))

  have hNearZ :
      ∀ᶠ z in 𝓝 w, X mid z.im=rail right z.im :=
    him.eventually hNear

  have hSW : ∀ᶠ z in west, z.re<rail right z.im := by

    filter_upwards [
      hNearZ.filter_mono
        (show west≤𝓝 w from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in west, z.re<X mid z.im)]
      with z hz hs

    simpa only [hz] using hs

  have hSE : ∀ᶠ z in east, rail right z.im<z.re := by

    filter_upwards [
      hNearZ.filter_mono
        (show east≤𝓝 w from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in east, X mid z.im<z.re)]
      with z hz hs

    simpa only [hz] using hs

  -- Exact physical labels on the two ordinary
  -- sorted sides; no normal-limit upgrade.

  have hTagW : ∀ᶠ z in west, Y z=tagW := by

    cases right

    · filter_upwards [hSW] with z hz
      simp only [Y,tagW,Bool.false_eq_true,
        if_false,openedGraphLipRegion,
        if_pos (Or.inl hz)]

    · have hLnear :=
        (hLC.tendsto.comp him).eventually_lt
          hre (hL.trans hR)

      have hχnear :=
        (hχC.tendsto.comp him).eventually_lt
          hre hR

      filter_upwards [
        hSW,
        hLnear.filter_mono nhdsWithin_le_nhds,
        hχnear.filter_mono nhdsWithin_le_nhds]
        with z hz h₁ h₂

      change rail false z.im<z.re at h₁
      change χ z.im<z.re at h₂

      simp only [Y,tagW,if_true,
        openedGraphLipRegion,
        if_neg (not_or.mpr
          ⟨not_lt_of_gt h₁,not_lt_of_gt hz⟩),
        if_neg (not_lt_of_gt h₂)]

  have hTagE : ∀ᶠ z in east, Y z=tagE := by

    cases right

    · have hRnear :=
        hre.eventually_lt
          (hRC.tendsto.comp him) (hL.trans hR)

      have hχnear :=
        hre.eventually_lt
          (hχC.tendsto.comp him) hL

      filter_upwards [
        hSE,
        hRnear.filter_mono nhdsWithin_le_nhds,
        hχnear.filter_mono nhdsWithin_le_nhds]
        with z hz h₁ h₂

      change z.re<rail true z.im at h₁
      change z.re<χ z.im at h₂

      simp only [Y,tagE,Bool.false_eq_true,
        if_false,openedGraphLipRegion,
        if_neg (not_or.mpr
          ⟨not_lt_of_gt hz,not_lt_of_gt h₁⟩),
        if_pos h₂]

    · filter_upwards [hSE] with z hz
      simp only [Y,tagE,if_true,
        openedGraphLipRegion,if_pos (Or.inr hz)]

  -- Literal stopped evaluator, not a separately
  -- chosen outer function.

  have hHeight :=
    him.eventually
      (Ioo_mem_nhds hSeam.1 hSeam.2)

  have hDiskN (tip : Bool) :
      ∀ᶠ z in 𝓝 w,
        (G.E tip).ρ<‖z-(G.E tip).chart.tip‖ := by

    have hc : Continuous
        (fun z : ℂ => ‖z-(G.E tip).chart.tip‖) :=
      (continuous_id.sub continuous_const).norm

    exact hc.continuousAt.tendsto.eventually
      (Ioi_mem_nhds (hDisk y hy tip))

  have hActual :
      ∀ᶠ z in 𝓝 w,
        H z=(Raw (Y z) z).ofLp k := by

    filter_upwards [
      hHeight,hDiskN false,hDiskN true]
      with z hz h₀ h₁

    have hBoth (tip : Bool) :
        (G.E tip).ρ≤‖z-(G.E tip).chart.tip‖ := by
      cases tip
      · exact h₀.le
      · exact h₁.le

    change (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp k=_

    rw [firstModeStoppedH_outer
      G q p a b u h R lam d ε (ε^8)
      χ c ell hBoth,
      d8ActualStoppedOuterLensLabel_middle
        G.E G.Q G.F (ε^8) χ
        (Ioo_subset_Icc_self hz)]

  have hW :
      Tendsto H west
        (𝓝 ((Raw tagW w).ofLp k)) := by

    apply ((hRaw tagW).tendsto.mono_left
      nhdsWithin_le_nhds).congr'

    filter_upwards [
      hActual.filter_mono
        (show west≤𝓝 w from nhdsWithin_le_nhds),
      hTagW] with z hz ht

    rw [hz,ht]

  have hE :
      Tendsto H east
        (𝓝 ((Raw tagE w).ofLp k)) := by

    apply ((hRaw tagE).tendsto.mono_left
      nhdsWithin_le_nhds).congr'

    filter_upwards [
      hActual.filter_mono
        (show east≤𝓝 w from nhdsWithin_le_nhds),
      hTagE] with z hz ht

    rw [hz,ht]

  -- B15: exact native jump.
  -- Both physical rails have west = east * J.

  have hJump :=
    firstMode_lipRawRow_jump
      q p a b u h R lam d ε χ c ell w

  refine ⟨hW,hE,?_⟩

  cases right
  · exact hJump.1
  · exact hJump.2

set_option maxHeartbeats 1600000 in
/-- Connect all available edge receipts to B35.

    Artificial edges use the conclusion of B54.
    Native edges retain distinct ordinary values.

    Missing native families and off-carrier
    analyticity remain explicit local inputs.
    No completed cell or hRep is assumed. -/
theorem native_row_regular_band_faces_from_receipts
    (G : D10ActualStoppedContour)
    (H : ℂ → ℂ)
    (carrier : Set ℂ)
    {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    {lo hi α β : ℝ}
    (hα : lo<α) (hαβ : α<β) (hβ : β<hi)
    (hOrd : ∀ y∈Ioo lo hi,
      StrictMono (fun e => X e y))
    (hDX : ∀ e y, y∈Ioo lo hi →
      HasDerivAt (X e) (X₁ e y) y)
    (hFib : ∀ z∈carrier, z.im∈Ioo lo hi →
      ∃ e, z.re=X e z.im)
    (hAnalytic : ∀ z, z.im∈Ioo lo hi →
      z∉carrier → AnalyticAt ℂ H z)
    (hWall : ∀ y∈Icc α β,
      ContinuousAt H (cartPoint (X 0 y) y) ∧
      ContinuousAt H
        (cartPoint (X (Fin.last (n+1)) y) y))
    (hAux : ∀ i tag, label i=Sum.inr tag →
      B19cCommonBanks H X i α β)
    (hNative : ∀ i src, label i=Sum.inl src →
      B55OrdinaryBanks H X i α β) :

    ∀ f : Fin (n+1),

      let Face :=
        physicalHorizontalStripFace X α β f

      let Closed :=
        physicalClosedHorizontalStripFace X α β f

      let F := extendFrom Face H

      ContinuousOn F Closed ∧
      EqOn F H Face ∧
      DifferentiableOn ℂ F Face ∧
      EqOn F H
        {z∈Closed |
          X f.castSucc z.im<z.re ∧
          z.re<X f.succ z.im} := by

  classical

  have hBanks (i : Fin n) :
      B55OrdinaryBanks H X i α β := by

    cases he : label i with
    | inl src =>
        exact hNative i src he
    | inr tag =>
        intro y hy
        obtain ⟨v,hW,hE⟩ :=
          hAux i tag he y hy
        exact ⟨v,v,hW,hE⟩

  have hInterior (e : Fin (n+2))
      (h₀ : e≠0)
      (h₁ : e≠Fin.last (n+1)) :
      ∃ i : Fin n, i.castSucc.succ=e := by

    have hz : e.val≠0 :=
      fun he => h₀ (Fin.ext he)

    have hl : e.val≠n+1 :=
      fun he => h₁ (Fin.ext he)

    let i : Fin n := ⟨e.val-1,by omega⟩

    exact ⟨i,Fin.ext (by
      change e.val-1+1=e.val
      omega)⟩

  intro f

  apply native_row_sorted_face_completion
    H carrier X X₁ f hα hαβ hβ
    hOrd hDX hFib hAnalytic

  · -- Left boundary of the cell: EAST bank.

    intro y hy

    by_cases h₀ : f.castSucc=0

    · rw [h₀]
      exact ⟨H _,
        (hWall y hy).1.tendsto.mono_left
          nhdsWithin_le_nhds⟩

    have h₁ : f.castSucc≠Fin.last (n+1) := by
      intro he
      have hh := congrArg Fin.val he
      change f.val=n+1 at hh
      omega

    obtain ⟨i,hi⟩ :=
      hInterior f.castSucc h₀ h₁

    obtain ⟨vW,vE,hW,hE⟩ :=
      hBanks i y hy

    rw [←hi]
    exact ⟨vE,hE⟩

  · -- Right boundary of the cell: WEST bank.

    intro y hy

    by_cases h₁ : f.succ=Fin.last (n+1)

    · rw [h₁]
      exact ⟨H _,
        (hWall y hy).2.tendsto.mono_left
          nhdsWithin_le_nhds⟩

    have h₀ : f.succ≠0 := by
      intro he
      have hh := congrArg Fin.val he
      change f.val+1=0 at hh
      omega

    obtain ⟨i,hi⟩ :=
      hInterior f.succ h₀ h₁

    obtain ⟨vW,vE,hW,hE⟩ :=
      hBanks i y hy

    rw [←hi]
    exact ⟨vW,hW⟩

end
end Nuttall.DeficitII
