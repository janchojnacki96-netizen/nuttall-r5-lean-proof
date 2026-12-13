import Nuttall.DeficitIIFirstModeReflectedUpperObliqueGerm
import Nuttall.DeficitIIGenericArtificialEdgeFlux
import Nuttall.DeficitIActualAuxiliaryAiryModelAngle
import Nuttall.DeficitIActualStrictDiskOldSourceClearance
import Nuttall.DeficitIActualSortedStrictFaceAvoidsInternalOblique
import Nuttall.DeficitIPhysicalCanonicalInverseReflectionCommonBall

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance

open scoped Topology Matrix Interval ComplexConjugate

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual final reflected oblique.

    Geometry is obtained from the existing event calendar.
    B30 supplies the common analytic germ.
    Actual sorted-edge isolation supplies strict banks.
    B34 cancels the original physical upward flux.

    No completed neighboring cell is assumed. -/
theorem firstMode_lower_negativeOblique_band_before_completion
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {Lc F₁ F₂ : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ tip,
      PhysicalEndpointInverseCertificate
        (G.E tip).chart.tip (Lc tip)
        G.Q.R G.Q.S
        (dlo tip) (dhi tip) G.Q.K)
    (C : ∀ tip,
      Chart G.Q (G.E tip).chart.tip
        (G.F tip) (F₁ tip) (F₂ tip)
        (D tip).Z (D tip).Z₁ (sideSign tip))
    (hInvNear : ∀ᶠ l in 𝓝 (0:ℂ),
      (D false).Z (conj l)=conj ((D true).Z l))
    (c : Fin p → ℂ) (ell : ℂ) (k : Fin 2)
    (hq : 0 < q)
    (hd : 0 < d)
    (hu : 0 < u)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hEven : ∀ y ∈ Icc (-b) b, χ (-y)=χ y)
    (hTipU : (G.E true).chart.tip=cartPoint a b)
    (hTipL : (G.E false).chart.tip=cartPoint a (-b))
    (hOut : (G.E false).o = -I)
    (hRad : ∀ tip : Bool, (G.E tip).ρ=ε^8)
    (hTube : ε^8 ≤ r)
    (hρR : (G.E false).ρ ≤ G.Q.R)
    (hρb : (G.E false).ρ < b)
    (hGap : 2*(G.E false).ρ ≤
      ‖(G.E false).chart.tip-
        (G.E true).chart.tip‖)
    (hdhi : 0 < dhi false)
    (hC₁ : 2*dhi false ≤ G.Q.C₁)
    (hClip : G.Q.C₁*(G.E false).ρ ≤ G.Q.S)
    (hBranch :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε ((D true).Z l)
          (curvedRoot a b χ ((D true).Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ))
    {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i =
      Sum.inr (some (Sum.inr (false,some false))))
    {lo hi α β : ℝ}
    (hα : lo < α)
    (hαβ : α < β)
    (hβ : β < hi)
    (hDX : ∀ e y, y ∈ Ioo lo hi →
      HasDerivAt (X e) (X₁ e y) y)
    (hOrd : ∀ y ∈ Ioo lo hi,
      StrictMono (fun e => X e y))
    (hRow : ∀ y ∈ Ioo lo hi,
      cartPoint (X i.castSucc.succ y) y ∈
        d8AugmentedHeightParentCarrier
          G.E G.N G.R D G.Q.C₁ b χ (label i))
    (hFib :
      ∀ z ∈ ⋃ j, d8AugmentedHeightParentCarrier
        G.E G.N G.R D G.Q.C₁ b χ j,
        z.im ∈ Ioo lo hi →
          ∃ e, z.re=X e z.im)
    (Y : Set ℝ)
    (hDisjoint : Disjoint (Ioo lo hi) Y)
    (hTipY : (G.E false).chart.tip.im ∈ Y)
    (pole : ℂ) :

    let Ax := d8InternalAiryUnitAxis
      (D false)
      (actualInternalAiryDirection
        (actualAuxAiryDirection (some false)))
      G.Q.C₁ (G.E false).ρ

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp k

    let F := fun j : Fin (n+1) =>
      extendFrom (physicalHorizontalStripFace X α β j) H

    (∀ z ∈ Ax,
      ‖z-(G.E false).chart.tip‖=(G.E false).ρ →
      z.im ∈ Y) →

    (∀ z ∈ Ax,
      z ∈ curvedCut b χ → z.im ∈ Y) →

    (∀ tip z, z ∈ Ax →
      z ∈ actualOriginalVerticalDiskPiece G.E tip →
      z.im ∈ Y) →

    B19cCommonBanks H X i α β ∧

    graphUpward
      (fun z => F i.castSucc z/(z-pole))
      α β (X i.castSucc.succ) (X₁ i.castSucc.succ) -

    graphUpward
      (fun z => F i.succ z/(z-pole))
      α β (X i.succ.castSucc) (X₁ i.succ.castSucc) = 0 := by

  classical
  intro Ax H F hSphereY hKY hVY

  let mid := i.castSucc.succ

  have hY (y : ℝ) (hy : y ∈ Icc α β) :
      y ∈ Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  have hCont (e : Fin (n+2)) :
      ContinuousOn (X e) (Ioo lo hi) :=
    fun y hy =>
      (hDX e y hy).continuousAt.continuousWithinAt

  have hSpos : 0 < G.Q.S :=
    G.Q.t₀_pos.trans
      (G.Q.t₀_lt_t₁.trans G.Q.t₁_lt_S)

  have hEqual :
      (G.E (!false)).ρ=(G.E false).ρ := by
    simp only [hRad]

  have hTipIm :
      (G.E false).chart.tip.im=
        (if false then b else -b) := by
    simp only [hTipL,cartPoint_im,
      Bool.false_eq_true,if_false]

  -- B30 needs only the actual inverse functions.
  -- No dependent certificate casts are necessary.

  have CU : Chart G.Q (cartPoint a b)
      (G.F true) (F₁ true) (F₂ true)
      (D true).Z (D true).Z₁ 1 := by
    simpa only [hTipU,sideSign,if_true] using C true

  have CL : Chart G.Q (cartPoint a (-b))
      (G.F false) (F₁ false) (F₂ false)
      (D false).Z (D false).Z₁ (-1) := by
    simpa only [hTipL,sideSign,
      Bool.false_eq_true,if_false] using C false

  have hInv :=
    physicalEndpointInverse_reflection_on_common_ball
      (D true) (D false) hSpos hInvNear

  have hb := HS.graph.height_pos

  have hEnds : χ (-b)=a ∧ χ b=a :=
    ⟨HS.graph.left_end,HS.graph.right_end⟩

  have hTipKU : cartPoint a b ∈ curvedCut b χ := by
    refine ⟨?_,?_⟩
    · rw [cartPoint_im]
      exact ⟨by linarith only [hb],le_rfl⟩
    · simp [cartPoint_re,cartPoint_im,hEnds.2]

  have hTipKL : cartPoint a (-b) ∈ curvedCut b χ := by
    refine ⟨?_,?_⟩
    · rw [cartPoint_im]
      exact ⟨le_rfl,by linarith only [hb]⟩
    · simp [cartPoint_re,cartPoint_im,hEnds.1]

  have hCenter :
      conj (cartPoint a (-b))=cartPoint a b := by
    apply Complex.ext <;>
      simp [cartPoint_re,cartPoint_im,
        Complex.conj_re,Complex.conj_im]

  have hNorm (z : ℂ) :
      ‖conj z-cartPoint a b‖ =
        ‖z-cartPoint a (-b)‖ := by
    rw [←hCenter,←map_sub,Complex.norm_conj]

  have hDomain (z A : ℂ)
      (hA : A ∈ curvedCut b χ)
      (hz : ‖z-A‖ < ε^8) :
      z ∈ firstModeLogDomain d := by
    apply HS.tube_subset
    change infDist z (curvedCut b χ) < r
    have hh := infDist_le_dist_of_mem (x:=z) hA
    rw [dist_eq_norm] at hh
    exact (hh.trans_lt hz).trans_le hTube

  -- Same physical admission as B39,
  -- with the actual negative oblique label.

  have hAdmission :=
    actual_regular_auxiliary_Airy_axis_physical_admission
      G.E G.Q G.F F₁ F₂ Lc
      (fun tip => (D tip).Z₁)
      D C false (some false)
      (b:=b) (χ:=χ) Y
      hρR hdhi hC₁ hClip
      hGap hEqual hρb hTipIm
      hTipY hSphereY hKY hVY

  have hBanks : B19cCommonBanks H X i α β := by

    intro y hy

    let w := cartPoint (X mid y) y

    have hy' : w.im ∈ Ioo lo hi := by
      rw [show w.im=y from cartPoint_im _ _]
      exact hY y hy

    have hw' : w.re=X mid w.im := by
      simp only [w,cartPoint_re,cartPoint_im]

    have hwY : w.im ∉ Y := by
      intro hh
      exact (Set.disjoint_left.mp hDisjoint) hy' hh

    have hCarrier := hRow y (hY y hy)

    rw [hLabel] at hCarrier

    change w ∈ Ax at hCarrier

    obtain ⟨s,hs,hsS,hPoint,hFw,hModel,
      hwR,hIn,hOther,hIm,hK,hV⟩ :=
      hAdmission w hCarrier hwY

    have hAngle :
        (G.F false w).arg= -(2*Real.pi/3) := by
      simpa only [Bool.false_eq_true,if_false] using
        (actual_auxiliary_oblique_model_argument
          false hs hFw).2

    have hSrc :
        w ∉ range (physicalMomentPoint a b χ) :=
      actual_strict_disk_off_old_source_of_K_and_short_clearance
        G.E false hTipL hOut hρb hIn
        hEnds hK (hV false)

    -- Actual reflected upper model admission.

    have hwL :
        w ∈ ball (cartPoint a (-b)) G.Q.R := by
      simpa only [hTipL] using hwR

    have hv :
        conj w ∈ ball (cartPoint a b) G.Q.R := by
      rw [mem_ball,dist_eq_norm,hNorm]
      rw [mem_ball,dist_eq_norm] at hwL
      exact hwL

    obtain ⟨hForward,hModelU⟩ :=
      actual_auxiliary_lower_reflected_model_admission
        CU CL hInv
        (ball_subset_closedBall hwL) hModel

    have hDisk :
        ‖w-cartPoint a (-b)‖ < ε^8 := by
      simpa only [hTipL,hRad] using hIn

    have hDiskU :
        ‖conj w-cartPoint a b‖ < ε^8 := by
      rw [hNorm]
      exact hDisk

    have hCutU : conj w ∉ curvedCut b χ := by
      intro hz
      apply hSrc
      rw [physicalMomentPoint_range_eq hEnds]
      apply Or.inl
      change (conj w).im ∈ Icc (-b) b ∧
        (conj w).re=χ (conj w).im at hz
      rw [Complex.conj_im,Complex.conj_re] at hz
      have hyw : w.im ∈ Icc (-b) b :=
        ⟨by linarith only [hz.1.2],
         by linarith only [hz.1.1]⟩
      exact ⟨hyw,by simpa only [hEven _ hyw] using hz.2⟩

    -- B30: common analytic germ, without
    -- assigning the literal value on the seam.

    obtain ⟨A,hA,hEq⟩ :=
      firstModeStoppedH_lower_negativeOblique_common_germ
        G CU CL hInv c ell hq hd hu HS hI hEven
        hv hModelU hCutU
        (hDomain (conj w) (cartPoint a b)
          hTipKU hDiskU)
        (hDomain w (cartPoint a (-b))
          hTipKL hDisk)
        hSrc hIm hIn hAngle hBranch

    -- Local guards for the actual sorted
    -- strict-face isolation theorem.

    have hFc :=
      ((C false).forward w
        (ball_subset_closedBall hwR)).1.continuousAt

    have hModelN : ∀ᶠ z in 𝓝 w,
        G.F false z ∈ ball (0:ℂ) G.Q.S :=
      hFc.tendsto.eventually
        (isOpen_ball.mem_nhds hModel)

    have hDiskN : ∀ᶠ z in 𝓝 w,
        ‖z-(G.E false).chart.tip‖ <
          (G.E false).ρ :=
      ((show Continuous (fun z : ℂ =>
        ‖z-(G.E false).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually
          (Iio_mem_nhds hIn)

    have hGuard : ∀ᶠ z in 𝓝 w,
        z ∈ closedBall (G.E false).chart.tip
          (G.E false).ρ ∧
        G.F false z ∈ closedBall (0:ℂ) G.Q.S ∧
        G.F false z =
          Lc false (z-(G.E false).chart.tip) := by

      filter_upwards [hDiskN,hModelN]
        with z hz hm

      have hzD :
          z ∈ closedBall (G.E false).chart.tip
            (G.E false).ρ := by
        rw [mem_closedBall,dist_eq_norm]
        exact hz.le

      have hzR :
          z ∈ closedBall (G.E false).chart.tip
            G.Q.R := by
        rw [mem_closedBall,dist_eq_norm]
        exact hz.le.trans hρR

      have hmC := ball_subset_closedBall hm

      have hBack :
          (D false).Z (G.F false z)=z :=
        (C false).left z hzR hmC

      have he :=
        ((D false).right (G.F false z) hmC).2

      rw [hBack] at he

      exact ⟨hzD,hmC,he.symm⟩

    -- Physical WEST/EAST filters.
    -- No reflection of boundary orientation.

    let side (west : Bool) : Set ℂ :=
      {z | if west then z.re<X mid z.im
        else X mid z.im<z.re}

    have hBank (west : Bool) :
        Tendsto H (𝓝[side west] w) (𝓝 (A w k)) := by

      have hOff : ∀ᶠ z in 𝓝[side west] w,
          (G.F false z).arg ≠ -(2*Real.pi/3) := by

        simpa only [side,Bool.false_eq_true,if_false] using
          actual_sorted_strict_face_eventually_avoids_chart_oblique
            G.E G.F G.N G.R D G.Q.C₁ b χ
            false false west X mid hy' hw'
            hCont hOrd hdhi hC₁ hρR hSpos.le
            hFib hGuard

      have hAgree :
          (fun z => A z k) =ᶠ[𝓝[side west] w] H := by

        filter_upwards [
          hOff,
          hEq.filter_mono
            (nhdsWithin_le_nhds (s:=side west))]
          with z hz he

        exact (congrFun (he hz) k).symm

      exact ((hA k).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' hAgree

    exact ⟨A w k,
      by simpa only [side,if_true] using hBank true,
      by simpa only [side,Bool.false_eq_true,if_false]
        using hBank false⟩

  -- B34: exact weighted cancellation
  -- before completing either adjacent cell.

  have hXC (e : Fin (n+2)) :
      ContinuousOn (X e) (Icc α β) :=
    fun y hy =>
      (hDX e y (hY y hy)).continuousAt.continuousWithinAt

  have hOC (y : ℝ) (hy : y ∈ Icc α β) :
      StrictMono (fun e => X e y) :=
    hOrd y (hY y hy)

  exact ⟨hBanks,
    native_row_sorted_artificial_edge_flux_zero
      H X X₁ i hαβ hXC hOC pole hBanks⟩

end
end Nuttall.DeficitII
