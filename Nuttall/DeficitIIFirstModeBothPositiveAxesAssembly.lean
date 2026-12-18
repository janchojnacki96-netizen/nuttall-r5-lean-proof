import Nuttall.DeficitIIFirstModeLowerPositiveAxisGerm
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

open scoped Topology Matrix Interval ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- Transport the dependent center index,
    retaining both inverse jets and the chart.

    The atlas functions themselves do not change. -/
private theorem b38_transport_inverse_chart
    {Q : Scales} {A B : ℂ}
    {Lc F F₁ F₂ : ℂ → ℂ}
    {dlo dhi σ : ℝ}
    (e : A=B)
    (D : PhysicalEndpointInverseCertificate
      A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ σ) :
    let DD : PhysicalEndpointInverseCertificate
      B Lc Q.R Q.S dlo dhi Q.K := e ▸ D
    DD.Z=D.Z ∧
    DD.Z₁=D.Z₁ ∧
    Chart Q B F F₁ F₂ DD.Z DD.Z₁ σ := by
  cases e
  exact ⟨rfl,rfl,C⟩

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both actual positive model axes.

    One geometric admission producer.
    Upper analytic germ: B21.
    Lower analytic germ: B22.
    Artificial-edge cancellation: B34.

    Neither neighboring face is completed
    as an input to this theorem. -/
theorem firstMode_positiveAxes_band_before_completion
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
    (hTip : ∀ tip : Bool,
      (G.E tip).chart.tip =
        cartPoint a (if tip then b else -b))
    (hOut : ∀ tip : Bool,
      (G.E tip).o=if tip then I else -I)
    (hRad : ∀ tip : Bool, (G.E tip).ρ=ε^8)
    (hTube : ε^8 ≤ r)
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
    (hρb : ε^8 < b)
    (hdhiU : 0 < dhi true)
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
    (tip : Bool)
    (hdhi : 0 < dhi tip)
    (hC₁ : 2*dhi tip ≤ G.Q.C₁)
    (hClip : G.Q.C₁*(G.E tip).ρ ≤ G.Q.S)
    (hGap : 2*(G.E tip).ρ ≤
      ‖(G.E tip).chart.tip-
        (G.E (!tip)).chart.tip‖)
    {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i =
      Sum.inr (some (Sum.inr (tip,none))))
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
    (hTipY : (G.E tip).chart.tip.im ∈ Y)
    (pole : ℂ) :

    let Ax := d8InternalAiryUnitAxis
      (D tip) (1:ℂ) G.Q.C₁ (G.E tip).ρ

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp k

    let F := fun j : Fin (n+1) =>
      extendFrom (physicalHorizontalStripFace X α β j) H

    (∀ z ∈ Ax,
      ‖z-(G.E tip).chart.tip‖=(G.E tip).ρ →
      z.im ∈ Y) →

    (∀ z ∈ Ax,
      z ∈ curvedCut b χ → z.im ∈ Y) →

    (∀ t z, z ∈ Ax →
      z ∈ actualOriginalVerticalDiskPiece G.E t →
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
    rw [←hRad tip]
    exact (G.E tip).ρ_pos

  have hRho : (G.E tip).ρ ≤ G.Q.R := by
    rw [hRad tip]
    linarith only [hρ,hρR]

  have hRhoB : (G.E tip).ρ < b := by
    simpa only [hRad] using hρb

  have hEqual :
      (G.E (!tip)).ρ=(G.E tip).ρ := by
    simp only [hRad]

  have hTipIm :
      (G.E tip).chart.tip.im=
        (if tip then b else -b) := by
    rw [hTip tip,cartPoint_im]

  have hEnds : χ (-b)=a ∧ χ b=a :=
    ⟨HS.graph.left_end,HS.graph.right_end⟩

  -- Both genuine chart certificates,
  -- transported without changing their functions.

  have hTipU :
      (G.E true).chart.tip=cartPoint a b := by
    simpa only [if_true] using hTip true

  have hTipL :
      (G.E false).chart.tip=cartPoint a (-b) := by
    simpa only [Bool.false_eq_true,if_false]
      using hTip false

  let DU : PhysicalEndpointInverseCertificate
      (cartPoint a b) (Lc true)
      G.Q.R G.Q.S (dlo true) (dhi true) G.Q.K :=
    hTipU ▸ D true

  let DL : PhysicalEndpointInverseCertificate
      (cartPoint a (-b)) (Lc false)
      G.Q.R G.Q.S (dlo false) (dhi false) G.Q.K :=
    hTipL ▸ D false

  obtain ⟨hZU,hZU₁,hCU⟩ :=
    b38_transport_inverse_chart
      hTipU (D true) (C true)

  obtain ⟨hZL,hZL₁,hCL⟩ :=
    b38_transport_inverse_chart
      hTipL (D false) (C false)

  change DU.Z=(D true).Z at hZU
  change DU.Z₁=(D true).Z₁ at hZU₁

  change DL.Z=(D false).Z at hZL
  change DL.Z₁=(D false).Z₁ at hZL₁

  have CU : Chart G.Q (cartPoint a b)
      (G.F true) (F₁ true) (F₂ true)
      DU.Z DU.Z₁ 1 := hCU

  have CL : Chart G.Q (cartPoint a (-b))
      (G.F false) (F₁ false) (F₂ false)
      DL.Z DL.Z₁ (-1) := hCL

  have hInvNear' : ∀ᶠ l in 𝓝 (0:ℂ),
      DL.Z (conj l)=conj (DU.Z l) := by
    simpa only [hZU,hZL] using hInvNear

  have hAxis' :
      μ*‖DU.Z₁ 0‖ ≤ (-DU.Z₁ 0).re := by
    simpa only [hZU₁] using hAxis

  have hBranch' :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε (DU.Z l)
          (curvedRoot a b χ (DU.Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ) := by
    simpa only [hZU] using hBranch

  -- EXACTLY the same geometric producer as B37.

  have hAdmission :=
    actual_regular_auxiliary_Airy_axis_physical_admission
      G.E G.Q G.F F₁ F₂ Lc
      (fun t => (D t).Z₁)
      D C tip none
      (b:=b) (χ:=χ) Y
      hRho hdhi hC₁ hClip
      hGap hEqual hRhoB hTipIm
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

    have hPoint' : w=(D tip).Z (s:ℂ) := by
      change w=(D tip).Z ((1:ℂ)*(s:ℂ)) at hPoint
      simpa only [one_mul] using hPoint

    have hFw' : G.F tip w=(s:ℂ) := by
      change G.F tip w=(1:ℂ)*(s:ℂ) at hFw
      simpa only [one_mul] using hFw

    -- Original-source exclusion, shared
    -- by both physical disks.

    have hSrc :
        w ∉ range (physicalMomentPoint a b χ) :=
      actual_strict_disk_off_old_source_of_K_and_short_clearance
        G.E tip (hTip tip) (hOut tip)
        hRhoB hIn hEnds hK (hV tip)

    -- Only the analytic producer depends
    -- on the selected endpoint.

    have hAt : AnalyticAt ℂ H w := by

      cases tip

      · -- LOWER disk: use the literal B22 germ.

        have hp : w=DL.Z (s:ℂ) := by
          simpa only [hZL] using hPoint'

        have hIn' :
            ‖DL.Z (s:ℂ)-(G.E false).chart.tip‖ <
              (G.E false).ρ := by
          rw [←hp]
          exact hIn

        have hSrc' :
            DL.Z (s:ℂ) ∉
              range (physicalMomentPoint a b χ) := by
          rw [←hp]
          exact hSrc

        have ha :=
          firstModeStoppedH_lower_positive_axis_analyticAt
            (q:=q) (h:=h) (R:=R)
            (lam:=lam) (ε:=ε)
            G DU DL CU CL hInvNear'
            c ell hq hd hu HS hI
            hTipL hRad hTube hdhiU
            hρR hρS hSmall
            hμ hAxis' hAngle hBranch'
            hs hsS k hIn' hSrc'

        rw [hp]
        exact ha

      · -- UPPER disk: use the literal B21 germ.

        have hPos : 0 < (G.F true w).re := by
          simpa only [hFw',Complex.ofReal_re]
            using hs

        have hOld : (G.F true w).arg=0 := by
          apply Complex.arg_eq_zero_iff.mpr
          exact ⟨hPos.le,by
            rw [hFw']
            exact Complex.ofReal_im _⟩

        exact firstModeStoppedH_positive_axis_analyticAt
          (q:=q) (h:=h) (R:=R)
          (lam:=lam) (ε:=ε)
          G DU CU c ell hq hd hu HS hI
          hTipU hRad hTube hdhiU
          hρR hρS hSmall
          hμ hAxis' hAngle
          hIn hOther hSrc hIm hOld hPos
          hBranch' k

    -- Both ordinary banks follow from
    -- the analytic literal row at w.

    exact ⟨H w,
      hAt.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds,
      hAt.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds⟩

  have hXC (e : Fin (n+2)) :
      ContinuousOn (X e) (Icc α β) :=
    fun y hy =>
      (hDX e y (hY y hy)).continuousAt.continuousWithinAt

  have hOC (y : ℝ) (hy : y ∈ Icc α β) :
      StrictMono (fun e => X e y) :=
    hOrd y (hY y hy)

  -- B34: unchanged physical upward orientation.

  exact ⟨hBanks,
    native_row_sorted_artificial_edge_flux_zero
      H X X₁ i hαβ hXC hOC pole hBanks⟩

end
end Nuttall.DeficitII
