import Nuttall.DeficitIIFirstModeShortVerticalBanks
import Nuttall.DeficitIIFirstModeVerticalJump
import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows
import Nuttall.DeficitICauchyActualStoppedHExteriorRays
import Nuttall.DeficitIActualNativeSortedFragmentTrimmedFaceFlux

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.JumpAlgebra

open scoped Topology Matrix Interval BigOperators

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Weight-independent geometric part of the
    Part I exterior-ray admission.

    In particular, chart cutoff points are
    covered by the active-label buffer. -/
theorem firstMode_native_ray_none_labels
    (G : D10ActualStoppedContour)
    {b ε s : ℝ} {χ : ℝ → ℝ}
    {F₁ F₂ Z₁ : Bool → ℂ → ℂ}
    (tip : Bool)
    (C : Chart G.Q (G.E tip).chart.tip
      (G.F tip) (F₁ tip) (F₂ tip)
      (G.E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hTip : ∀ e,
      (G.E e).chart.tip.im=sideSign e*b)
    (hOut : (G.E tip).o=if tip then I else -I)
    (hb : 0<b) (hs : 0<s)
    (hρ : ε^8∈Ioc 0 G.Q.ρmax)
    (hSmall : 2*G.Q.c₁≤G.Q.C₁)
    (hPad :
      G.Q.V*(G.Q.c₁*ε^8)≤d8AxisFixedWidth G.Q)
    (hWidth : G.Q.c₁*ε^8≤(G.Q.t₁-G.Q.t₀)/2)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true) :

    let w := (G.E tip).outRay s

    (∀ e, (G.E e).ρ<‖w-(G.E e).chart.tip‖) ∧

    (∀ᶠ z in 𝓝 w,
      d8ActualStoppedOuterLensLabel
        G.E G.Q (ε^8) G.F χ z=none) := by

  intro w

  obtain ⟨hV,hAt,hDisk⟩ :=
    d8ActualStoppedOutRay_physical_admission
      G.E G.Q G.F F₁ F₂ Z₁ tip C
      hRad hTip hOut hρ.1 hb hs

  have hY : ∀ᶠ z in 𝓝 w,
      if tip then
        d8ActualStoppedLensSeam G.E G.Q true<z.im
      else
        z.im<d8ActualStoppedLensSeam G.E G.Q false := by
    cases tip
    · exact (Complex.continuous_im.tendsto w).eventually
        (Iio_mem_nhds hAt)
    · exact (Complex.continuous_im.tendsto w).eventually
        (Ioi_mem_nhds hAt)

  have hShell : ∀ᶠ z in 𝓝 w,

      (if tip then
        d8ActualStoppedLensSeam G.E G.Q true<z.im
      else
        z.im<d8ActualStoppedLensSeam G.E G.Q false) →

      (d8ActualStoppedEndpointChartRegion
        G.E G.Q G.F tip z →

        endpointTwoLipAngularRegion tip
          (lensTurnAngleAtSq
            (ε^8) G.Q.c₁ G.Q.C₁)
          (G.F tip z)=none) := by

    by_cases hPhys :
        ‖w-(G.E tip).chart.tip‖<G.Q.R

    · have hPP :
          w∈closedBall (G.E tip).chart.tip G.Q.R :=
        mem_closedBall.mpr
          (by simpa only [dist_eq_norm] using hPhys.le)

      have hCont := (C.forward w hPP).1.continuousAt

      by_cases hMod : ‖G.F tip w‖<G.Q.S

      · have hM :
            G.F tip w∈closedBall (0:ℂ) G.Q.S :=
          mem_closedBall.mpr
            (by simpa only [dist_zero_right] using hMod.le)

        have hRe :=
          (C.outward_vertical_forward_re
            (add_pos hρ.1 hs) hV hPP hM).2

        have hNear : ∀ᶠ z in 𝓝 w, 0<(G.F tip z).re :=
          ((Complex.continuous_re.continuousAt.comp
            hCont).tendsto).eventually
              (Ioi_mem_nhds hRe)

        exact hNear.mono fun z hz _ _ =>
          endpointTwoLipAngularRegion_none_of_re_nonneg
            hρ.1 G.Q.c₁_pos hSmall tip hz.le

      · have ht₁ : G.Q.t₁<‖G.F tip w‖ :=
          G.Q.t₁_lt_S.trans_le (le_of_not_gt hMod)

        have hNear : ∀ᶠ z in 𝓝 w,
            G.Q.t₁<‖G.F tip z‖ :=
          hCont.norm.tendsto.eventually
            (Ioi_mem_nhds ht₁)

        filter_upwards [hNear] with z hz
        intro hy hZ
        by_contra hActive

        exact (not_lt_of_ge hz.le)
          (d8ActualStoppedEndpoint_activeLabel_in_chart_buffer
            G.E G.Q G.F F₁ F₂ Z₁ tip C
            hρ hSmall hPad hWidth hy hZ hActive).1

    · have hReach :
          G.Q.V*G.Q.t₁<‖w-(G.E tip).chart.tip‖ :=
        G.Q.physical_clearance.trans_le
          (le_of_not_gt hPhys)

      have hc : Continuous
          (fun z : ℂ => ‖z-(G.E tip).chart.tip‖) :=
        (continuous_id.sub continuous_const).norm

      have hNear : ∀ᶠ z in 𝓝 w,
          G.Q.V*G.Q.t₁<‖z-(G.E tip).chart.tip‖ :=
        hc.continuousAt.tendsto.eventually
          (Ioi_mem_nhds hReach)

      filter_upwards [hNear] with z hz
      intro hy hZ
      by_contra hActive

      exact (not_le_of_gt hz)
        (d8ActualStoppedEndpoint_activeLabel_in_chart_buffer
          G.E G.Q G.F F₁ F₂ Z₁ tip C
          hρ hSmall hPad hWidth hy hZ hActive).2

  refine ⟨hDisk,?_⟩

  filter_upwards [hY,hShell] with z hy hz

  by_cases hZ :
      d8ActualStoppedEndpointChartRegion
        G.E G.Q G.F tip z

  · rw [d8ActualStoppedOuterLensLabel_endpoint
      G.E G.Q G.F (ε^8) χ tip hOrder hy hZ,
      hz hy hZ]

  · cases tip
    · have hy' :
          z.im<d8ActualStoppedLensSeam G.E G.Q false :=
        hy

      simp only [d8ActualStoppedOuterLensLabel,
        if_pos hy',if_neg hZ]

    · have hy' :
          d8ActualStoppedLensSeam G.E G.Q true<z.im :=
        hy

      have hL :
          ¬ z.im<d8ActualStoppedLensSeam G.E G.Q false :=
        not_lt_of_ge (hOrder.trans hy'.le)

      simp only [d8ActualStoppedOuterLensLabel,
        if_neg hL,if_pos hy',if_neg hZ]

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual sorted native exterior-ray banks.

    The native source starts at the circle.
    The quantitative vertical Delta starts
    at the old endpoint.

    Both parameter conventions are retained.
    The native jump is NOT cancelled. -/
theorem firstMode_native_ray_band_row_banks
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U W : Set ℂ}
    {Lc F₁ F₂ : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ e,
      PhysicalEndpointInverseCertificate
        (G.E e).chart.tip (Lc e)
        G.Q.R G.Q.S (dlo e) (dhi e) G.Q.K)
    (C : ∀ e,
      Chart G.Q (G.E e).chart.tip
        (G.F e) (F₁ e) (F₂ e)
        (D e).Z (D e).Z₁ (sideSign e))
    (hZ : ∀ e, (G.E e).chart.Z=(D e).Z)
    (hTip : ∀ e,
      (G.E e).chart.tip=
        cartPoint a (if e then b else -b))
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hOut : ∀ e, (G.E e).o=if e then I else -I)
    (hρ : ε^8∈Ioc 0 G.Q.ρmax)
    (hSmall : 2*G.Q.c₁≤G.Q.C₁)
    (hPad :
      G.Q.V*(G.Q.c₁*ε^8)≤d8AxisFixedWidth G.Q)
    (hWidth : G.Q.c₁*ε^8≤(G.Q.t₁-G.Q.t₀)/2)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hu : 0<u) (hh : 0<h) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-
      (9/4-2*Real.log 2)))
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (tip : Bool)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (hParent :
      src.1=Sum.inl (tip,Sum.inr none))
    (circle : Bool → ℝ)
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
          G.E G.N G.R D G.Q.C₁ b χ (label i))
    (Y : Set ℝ)
    (hAvoid : Disjoint (Ioo lo hi) Y)
    (hAttachY : ((G.E tip).outRay 0).im∈Y) :

    let A :=
      CauchyPhysicalNativeCells.physicalSource
        (d8StoppedArcParents G.E G.N G.R) src

    let orient :=
      d8StoppedContourOrientation circle
        (fun _ => d8StoppedLipParent_direction)
        src.1

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell

    let mid := i.castSucc.succ

    ∀ y∈Icc α β,

      let w := cartPoint (X mid y) y

      let s := if tip then y-b-ε^8
        else -b-ε^8-y

      let Δ := firstModeVerticalDelta
        (q:ℝ) a b u h R lam d ε
        (sideSign tip) χ (ε^8+s)

      0<s ∧

      s∈A.support ∧

      A.point s=w ∧

      orient*(A.tangent s).im=1 ∧

      ∃ Hp Hm : D8Row,

        Hp=d8RowMul Hm (1+Δ) ∧
        ∀ k : Fin 2,
          Tendsto (fun z => (H z).ofLp k)
            (𝓝[{z : ℂ | z.re<X mid z.im}] w) (𝓝 (Hp.ofLp k)) ∧
          Tendsto (fun z => (H z).ofLp k)
            (𝓝[{z : ℂ | X mid z.im<z.re}] w) (𝓝 (Hm.ofLp k)) := by

  classical
  intro A orient ell H mid y hy w s Δ

  have hb := HS.graph.height_pos

  have hy' : y∈Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  have hAttach :
      ((G.E tip).outRay 0).im∉Ioo lo hi :=
    fun he => (Set.disjoint_left.mp hAvoid) he hAttachY

  have hNative (v : ℝ) (hv : v∈Ioo lo hi) :
      cartPoint (X mid v) v∈A.closedSource := by

    have he := hRow v hv
    rw [hLabel] at he
    exact he

  have hCoord :=
    actual_stopped_atlas_native_ray_row_coordinate
      G.E G.N G.R src tip hParent (hOut tip)
      (X mid) hAttach hNative

  have hX (v : ℝ) (hv : v∈Ioo lo hi) :
      X mid v=a := by
    rw [(hCoord v hv).1,hTip tip,cartPoint_re]

  have hs : 0<s := by

    have he := (hCoord y hy').2
    rw [hTip tip,cartPoint_im,hRad tip] at he

    cases tip
    · simp only [s,Bool.false_eq_true,if_false] at he ⊢
      linarith only [he]
    · simp only [s,if_true] at he ⊢
      linarith only [he]

  let t := ε^8+s

  have ht : 0<t :=
    add_pos hρ.1 hs

  have hwCart :
      w=cartPoint a (if tip then b+t else -b-t) := by

    change cartPoint (X mid y) y=_
    rw [hX y hy']

    congr 1

    cases tip <;>
      simp only [t,s,Bool.false_eq_true,
        if_false,if_true] <;> ring

  have hwRay : w=(G.E tip).outRay s := by

    rw [hwCart]
    unfold CauchyLensEndpointAssemblyData.outRay
      cauchyCircleOutRay

    rw [hTip tip,hRad tip,hOut tip]

    cases tip <;>
      simp [cartPoint,t] <;> push_cast <;> ring

  have hwDelta :
      exteriorPhaseRayPoint a b (sideSign tip) t=w := by

    rw [hwCart]

    cases tip <;>
      simp [exteriorPhaseRayPoint,sideSign,
        cartPoint] <;> push_cast <;> ring

  -- This is the actual native source,
  -- not an alternative parametrization.

  have hAeq :
      A=(G.E tip).analyticSource (Sum.inr none) := by

    change CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents G.E G.N G.R) src=_

    rcases src with ⟨parent,child⟩
    change parent=Sum.inl (tip,Sum.inr none) at hParent
    subst parent
    rfl

  have hsSupp :
      s∈(G.E tip).support (Sum.inr none) := by
    change s∈Ioi (0:ℝ)
    exact hs

  have hsA : s∈A.support := by
    rw [hAeq,(G.E tip).analyticSource_support]
    exact hsSupp

  have hPoint : A.point s=w := by
    rw [hAeq]
    exact ((G.E tip).analyticSource_point
      (Sum.inr none) hsSupp).trans hwRay.symm

  have hTangent : A.tangent s=(G.E tip).o := by
    rw [hAeq]
    exact (G.E tip).analyticSource_tangent
      (Sum.inr none) hsSupp

  have hOrient : orient=sideSign tip := by
    change d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction)
      src.1=_
    rw [hParent] <;> rfl

  have hSigned : orient*(A.tangent s).im=1 := by
    rw [hOrient,hTangent,hOut tip]
    cases tip <;> simp [sideSign]

  -- Actual exterior selector, on the full
  -- ambient neighborhood of the native point.

  have hTipIm (e : Bool) :
      (G.E e).chart.tip.im=sideSign e*b := by
    rw [hTip e,cartPoint_im]
    cases e <;> simp [sideSign]

  have C₀ : Chart G.Q (G.E tip).chart.tip
      (G.F tip) (F₁ tip) (F₂ tip)
      (G.E tip).chart.Z (D tip).Z₁
      (sideSign tip) := by
    rw [hZ tip]
    exact C tip

  obtain ⟨hDisk,hTag⟩ :=
    firstMode_native_ray_none_labels
      (χ:=χ) (F₁:=F₁) (F₂:=F₂) (Z₁:=fun e => (D e).Z₁)
      G tip C₀ hRad hTipIm
      (hOut tip) hb hs hρ hSmall
      hPad hWidth hOrder

  rw [←hwRay] at hDisk hTag

  let Ni := firstModeOuterModelInv a b d χ
  let N := firstModeOuterValueB16 a b d χ

  let S := firstModeLensRow none
    q p a b u h R lam d ε χ c ell

  let Raw := firstModeLipRawRow
    q p a b u h R lam d ε χ c ell none

  let J := upper
    (firstModePrefactor d w*
      Complex.exp ((q:ℂ)*
        phaseWithRoot a u h R lam ε w
          (curvedRoot a b χ w)))

  -- B49: original coefficients, original
  -- upward source orientation.

  obtain ⟨Sp,Sm,hSp,hSm,hSJ⟩ :=
    firstMode_vertical_none_row_banks
      (q:=q) (t:=t) (ε:=ε)
      c tip HS hu hh hd ht
      ha hb₂ hDegree hR hI

  rw [←hwCart] at hSp hSm hSJ

  have hSJ' : Sp=Sm ᵥ* J := hSJ

  -- B18: outer model is analytic at the
  -- exterior source point, although S jumps.

  have hCut : w∉curvedCut b χ := by

    intro he

    have hi := he.1
    rw [hwCart,cartPoint_im] at hi

    cases tip
    · simp only [Bool.false_eq_true,if_false] at hi
      linarith only [hi.1,ht]
    · simp only [if_true] at hi
      linarith only [hi.2,ht]

  have hNi (j₁ j₂ : Fin 2) :
      ContinuousAt (fun z => Ni z j₁ j₂) w :=
    (firstModeOuterModelInv_analyticAt_signed
      HS hCut j₁ j₂).continuousAt

  have hLim (k : Fin 2) {l : Filter ℂ} {v : Row2}
      (hl : l≤𝓝 w)
      (hv : Tendsto S l (𝓝 v)) :
      Tendsto (fun z => (Raw z).ofLp k) l
        (𝓝 ((v ᵥ* Ni w) k)) := by

    change Tendsto
      (fun z => (S z ᵥ* Ni z) k) l
      (𝓝 ((v ᵥ* Ni w) k))

    simp only [Matrix.vecMul_apply_eq_sum,
      Fin.sum_univ_two]

    exact
      (((tendsto_pi_nhds.mp hv) 0).mul
        ((hNi 0 k).tendsto.mono_left hl)).add
      (((tendsto_pi_nhds.mp hv) 1).mul
        ((hNi 1 k).tendsto.mono_left hl))

  -- B16: the EXISTING quantitative jump.
  -- Its argument is t=rho+s.

  have hΔ : Δ=N w*J*Ni w-1 := by

    have he :=
      firstModeVerticalDelta_eq_jump_sub_one
        (q:ℝ) a b u h R lam d ε
        (sideSign tip) χ t

    dsimp only at he
    rw [hwDelta] at he

    simpa only [Δ,t,N,J,Ni,
      Complex.ofReal_natCast] using he

  have hNiN : Ni w*N w=1 :=
    (outerModel_inverse
      (szegoInfinity a b χ (deriv χ)
        (firstModeLog d))
      (curvedGamma a b χ w)
      (szegoFunction a b χ (deriv χ)
        (firstModeLog d) w)
      (szegoInfinity_ne_zero _ _ _ _ _)
      (curvedGamma_ne_zero _ _ _ _)
      (Complex.exp_ne_zero _)).2

  have hJumpMat :
      Ni w*(1+Δ)=J*Ni w := by

    have he : 1+Δ=N w*J*Ni w := by
      rw [hΔ]
      abel

    rw [he]

    calc
      _ = (Ni w*N w)*J*Ni w := by
        simp only [mul_assoc]
      _ = _ := by rw [hNiN,one_mul]

  let Hp : D8Row := WithLp.toLp 2 (Sp ᵥ* Ni w)
  let Hm : D8Row := WithLp.toLp 2 (Sm ᵥ* Ni w)

  have hJump : Hp=d8RowMul Hm (1+Δ) := by

    change WithLp.toLp 2 (Sp ᵥ* Ni w)=
      WithLp.toLp 2 ((Sm ᵥ* Ni w) ᵥ* (1+Δ))

    rw [hSJ',Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMul,hJumpMat]

  -- Transfer raw-none banks to literal H.

  have hDiskN (e : Bool) :
      ∀ᶠ z in 𝓝 w,
        (G.E e).ρ<‖z-(G.E e).chart.tip‖ := by

    have hc : Continuous
        (fun z : ℂ => ‖z-(G.E e).chart.tip‖) :=
      (continuous_id.sub continuous_const).norm

    exact hc.continuousAt.tendsto.eventually
      (Ioi_mem_nhds (hDisk e))

  have hLiteral (k : Fin 2) :
      (fun z => (Raw z).ofLp k) =ᶠ[𝓝 w] (fun z => (H z).ofLp k) := by

    filter_upwards [
      hDiskN false,hDiskN true,hTag]
      with z h₀ h₁ hz

    have hBoth (e : Bool) :
        (G.E e).ρ≤‖z-(G.E e).chart.tip‖ := by
      cases e
      · exact h₀.le
      · exact h₁.le

    change (Raw z).ofLp k=
      (firstModeStoppedH
        G q p a b u h R lam d ε (ε^8)
        χ c ell z).ofLp k

    rw [firstModeStoppedH_outer
      G q p a b u h R lam d ε (ε^8)
      χ c ell hBoth,hz]

  -- Same sorted physical edge.
  -- Its abscissa is locally exactly a.

  have him : Tendsto Complex.im (𝓝 w) (𝓝 y) := by
    simpa only [w,cartPoint_im] using
      (Complex.continuous_im.continuousAt.tendsto :
        Tendsto Complex.im (𝓝 w) (𝓝 w.im))

  have hNear : ∀ᶠ z in 𝓝 w, X mid z.im=a :=
    (him.eventually (Ioo_mem_nhds hy'.1 hy'.2)).mono
      (fun z hz => hX z.im hz)

  let west := 𝓝[{z : ℂ | z.re<X mid z.im}] w
  let east := 𝓝[{z : ℂ | X mid z.im<z.re}] w

  have hWest :
      west≤𝓝[{z : ℂ | z.re<a}] w := by

    refine le_inf nhdsWithin_le_nhds ?_
    rw [Filter.le_principal_iff]

    filter_upwards [
      hNear.filter_mono
        (show west≤𝓝 w from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in west,z.re<X mid z.im)]
      with z hz hSide

    change z.re<a
    simpa only [hz] using hSide

  have hEast :
      east≤𝓝[{z : ℂ | a<z.re}] w := by

    refine le_inf nhdsWithin_le_nhds ?_
    rw [Filter.le_principal_iff]

    filter_upwards [
      hNear.filter_mono
        (show east≤𝓝 w from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in east,X mid z.im<z.re)]
      with z hz hSide

    change a<z.re
    simpa only [hz] using hSide

  refine ⟨hs,hsA,hPoint,hSigned,Hp,Hm,hJump,?_⟩
  intro k
  have hW := (hLim k nhdsWithin_le_nhds hSp).mono_left hWest
  have hE := (hLim k nhdsWithin_le_nhds hSm).mono_left hEast
  exact ⟨hW.congr' ((hLiteral k).filter_mono nhdsWithin_le_nhds),
    hE.congr' ((hLiteral k).filter_mono nhdsWithin_le_nhds)⟩

/-- Scalar form retained for the existing ray flux API. -/
theorem firstMode_native_ray_band_banks
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U W : Set ℂ}
    {Lc F₁ F₂ : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ e,
      PhysicalEndpointInverseCertificate
        (G.E e).chart.tip (Lc e)
        G.Q.R G.Q.S (dlo e) (dhi e) G.Q.K)
    (C : ∀ e,
      Chart G.Q (G.E e).chart.tip
        (G.F e) (F₁ e) (F₂ e)
        (D e).Z (D e).Z₁ (sideSign e))
    (hZ : ∀ e, (G.E e).chart.Z=(D e).Z)
    (hTip : ∀ e,
      (G.E e).chart.tip=
        cartPoint a (if e then b else -b))
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hOut : ∀ e, (G.E e).o=if e then I else -I)
    (hρ : ε^8∈Ioc 0 G.Q.ρmax)
    (hSmall : 2*G.Q.c₁≤G.Q.C₁)
    (hPad :
      G.Q.V*(G.Q.c₁*ε^8)≤d8AxisFixedWidth G.Q)
    (hWidth : G.Q.c₁*ε^8≤(G.Q.t₁-G.Q.t₀)/2)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (c : Fin p → ℂ) (k : Fin 2)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hu : 0<u) (hh : 0<h) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-
      (9/4-2*Real.log 2)))
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (tip : Bool)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (hParent :
      src.1=Sum.inl (tip,Sum.inr none))
    (circle : Bool → ℝ)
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
          G.E G.N G.R D G.Q.C₁ b χ (label i))
    (Y : Set ℝ)
    (hAvoid : Disjoint (Ioo lo hi) Y)
    (hAttachY : ((G.E tip).outRay 0).im∈Y) :

    let A :=
      CauchyPhysicalNativeCells.physicalSource
        (d8StoppedArcParents G.E G.N G.R) src

    let orient :=
      d8StoppedContourOrientation circle
        (fun _ => d8StoppedLipParent_direction)
        src.1

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp k

    let mid := i.castSucc.succ

    ∀ y∈Icc α β,

      let w := cartPoint (X mid y) y

      let s := if tip then y-b-ε^8
        else -b-ε^8-y

      let Δ := firstModeVerticalDelta
        (q:ℝ) a b u h R lam d ε
        (sideSign tip) χ (ε^8+s)

      0<s ∧

      s∈A.support ∧

      A.point s=w ∧

      orient*(A.tangent s).im=1 ∧

      ∃ Hp Hm : D8Row,

        Tendsto H
          (𝓝[{z : ℂ | z.re<X mid z.im}] w)
          (𝓝 (Hp.ofLp k)) ∧

        Tendsto H
          (𝓝[{z : ℂ | X mid z.im<z.re}] w)
          (𝓝 (Hm.ofLp k)) ∧

        Hp=d8RowMul Hm (1+Δ) := by
  intro A orient ell H mid y hy w s Δ
  obtain ⟨hs,hsA,hPt,hSign,Hp,Hm,hJump,hBank⟩ :=
    firstMode_native_ray_band_row_banks G D C hZ hTip hRad hOut hρ hSmall
      hPad hWidth hOrder c HS hu hh hd ha hb₂ hDegree hR hI tip src hParent
      circle X label i hLabel hα hβ hRow Y hAvoid hAttachY y hy
  exact ⟨hs,hsA,hPt,hSign,Hp,Hm,(hBank k).1,(hBank k).2,hJump⟩

end
end Nuttall.DeficitII
