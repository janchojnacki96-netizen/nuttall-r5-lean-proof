import Nuttall.DeficitIIFirstModePositiveAxisGerm
import Nuttall.DeficitIIGenericArtificialEdgeFlux
import Nuttall.DeficitIActualRegularAuxiliaryAiryAxisPhysicalAdmission
import Nuttall.DeficitIActualStrictDiskOldSourceClearance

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

open scoped Topology Matrix Interval

noncomputable section

set_option autoImplicit false

/-- Transport the center index without changing
    the actual inverse or its first jet. -/
private theorem b37_cast_inverse_fields
    {A B : ℂ} {Lc : ℂ → ℂ}
    {r S dlo dhi K : ℝ}
    (e : A=B)
    (D : PhysicalEndpointInverseCertificate
      A Lc r S dlo dhi K) :
    let DD : PhysicalEndpointInverseCertificate
      B Lc r S dlo dhi K := e ▸ D
    DD.Z=D.Z ∧ DD.Z₁=D.Z₁ := by
  cases e
  exact ⟨rfl,rfl⟩

private theorem b37_cast_chart
    {Q : Scales} {A B : ℂ}
    {Lc F F₁ F₂ : ℂ → ℂ}
    {dlo dhi σ : ℝ}
    (e : A=B)
    (D : PhysicalEndpointInverseCertificate
      A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ σ) :
    let DD : PhysicalEndpointInverseCertificate
      B Lc Q.R Q.S dlo dhi Q.K := e ▸ D
    Chart Q B F F₁ F₂ DD.Z DD.Z₁ σ := by
  cases e
  exact C

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual positive model axis of the upper disk.

    Admission and original-source clearance
    follow from the existing event calendar.

    B21 supplies literal analyticity.
    B34 supplies zero artificial-edge flux.

    No adjacent face completion is assumed. -/
theorem firstMode_positiveAxis_band_before_completion
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r μ : ℝ}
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
    (hTip : (G.E true).chart.tip=cartPoint a b)
    (hOut : (G.E true).o=I)
    (hRad : ∀ tip : Bool, (G.E tip).ρ=ε^8)
    (hTube : ε^8 ≤ r)
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
    (hρb : (G.E true).ρ < b)
    (hGap : 2*(G.E true).ρ ≤
      ‖(G.E true).chart.tip-
        (G.E false).chart.tip‖)
    (hdhi : 0 < dhi true)
    (hC₁ : 2*dhi true ≤ G.Q.C₁)
    (hClip : G.Q.C₁*(G.E true).ρ ≤ G.Q.S)
    (hSmall : G.Q.K*(2*ε^8) ≤ G.Q.V⁻¹/8)
    (hμ : 0 < μ)
    (hAxis :
      μ*‖(D true).Z₁ 0‖ ≤ (-(D true).Z₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8) < μ/G.Q.V)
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
      Sum.inr (some (Sum.inr (true,none))))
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
    (Y : Set ℝ)
    (hDisjoint : Disjoint (Ioo lo hi) Y)
    (hTipY : (G.E true).chart.tip.im ∈ Y)
    (pole : ℂ) :

    let Ax := d8InternalAiryUnitAxis
      (D true) (1:ℂ) G.Q.C₁ (G.E true).ρ

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp k

    let F := fun j : Fin (n+1) =>
      extendFrom (physicalHorizontalStripFace X α β j) H

    (∀ z ∈ Ax,
      ‖z-(G.E true).chart.tip‖=(G.E true).ρ →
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

  have hY (y : ℝ) (hy : y ∈ Icc α β) :
      y ∈ Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  have hρ : 0 < ε^8 := by
    rw [←hRad true]
    exact (G.E true).ρ_pos

  have hRho : (G.E true).ρ ≤ G.Q.R := by
    rw [hRad true]
    linarith only [hρ,hρR]

  have hEqual :
      (G.E (!true)).ρ=(G.E true).ρ := by
    simp only [hRad]

  have hTipIm :
      (G.E true).chart.tip.im=
        (if true then b else -b) := by
    simp only [hTip,cartPoint_im,if_true]

  have hEnds : χ (-b)=a ∧ χ b=a :=
    ⟨HS.graph.left_end,HS.graph.right_end⟩

  -- B21 uses the cartPoint-indexed certificate.
  -- Transport only that dependent index.

  let DU : PhysicalEndpointInverseCertificate
      (cartPoint a b) (Lc true)
      G.Q.R G.Q.S (dlo true) (dhi true) G.Q.K :=
    hTip ▸ D true

  have hDU : DU.Z=(D true).Z ∧
      DU.Z₁=(D true).Z₁ :=
    b37_cast_inverse_fields hTip (D true)

  have CU : Chart G.Q (cartPoint a b)
      (G.F true) (F₁ true) (F₂ true)
      DU.Z DU.Z₁ 1 :=
    b37_cast_chart hTip (D true) (C true)

  have hAxis' :
      μ*‖DU.Z₁ 0‖ ≤ (-DU.Z₁ 0).re := by
    simpa only [hDU.2] using hAxis

  have hBranch' :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε (DU.Z l)
          (curvedRoot a b χ (DU.Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ) := by
    simpa only [hDU.1] using hBranch

  -- Exact existing physical admission theorem.
  -- Regularity is obtained from the calendar.

  have hAdmission :=
    actual_regular_auxiliary_Airy_axis_physical_admission
      G.E G.Q G.F F₁ F₂ Lc
      (fun tip => (D tip).Z₁)
      D C true none
      (b:=b) (χ:=χ) Y
      hRho hdhi hC₁ hClip
      hGap hEqual hρb hTipIm
      hTipY hSphereY hKY hVY

  have hBanks : B19cCommonBanks H X i α β := by

    intro y hy

    let w := cartPoint (X i.castSucc.succ y) y

    have hwY : w.im ∉ Y := by
      rw [show w.im=y from cartPoint_im _ _]
      intro hh
      exact (Set.disjoint_left.mp hDisjoint)
        (hY y hy) hh

    have hCarrier := hRow y (hY y hy)

    rw [hLabel] at hCarrier

    change w ∈ Ax at hCarrier

    obtain ⟨s,hs,hsS,hPoint,hFw,hModel,
      hwR,hIn,hOther,hIm,hK,hV⟩ :=
      hAdmission w hCarrier hwY

    -- The positive-model label is literally
    -- the direction 1, not an oblique ray.

    have hFw' : G.F true w=(s:ℂ) := by
      change G.F true w=(1:ℂ)*(s:ℂ) at hFw
      simpa only [one_mul] using hFw

    have hPos : 0 < (G.F true w).re := by
      simpa only [hFw',Complex.ofReal_re] using hs

    have hOld : (G.F true w).arg=0 := by
      apply Complex.arg_eq_zero_iff.mpr
      exact ⟨hPos.le,by
        rw [hFw']
        exact Complex.ofReal_im _⟩

    -- Exclude the WHOLE original source,
    -- using cut and short-vertical clearance.

    have hSrc :
        w ∉ range (physicalMomentPoint a b χ) :=
      actual_strict_disk_off_old_source_of_K_and_short_clearance
        G.E true hTip hOut hρb hIn
        hEnds hK (hV true)

    -- B21 on the same row, coefficient,
    -- physical point and stopped contour.

    have hAt : AnalyticAt ℂ H w :=
      firstModeStoppedH_positive_axis_analyticAt
        (q:=q) (h:=h) (R:=R)
        (lam:=lam) (ε:=ε)
        G DU CU c ell hq hd hu HS hI
        hTip hRad hTube hdhi
        hρR hρS hSmall
        hμ hAxis' hAngle
        hIn hOther hSrc hIm hOld hPos
        hBranch' k

    exact ⟨H w,
      hAt.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds,
      hAt.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds⟩

  -- B34: physical upward orientation,
  -- with no prior face-completion assumptions.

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
