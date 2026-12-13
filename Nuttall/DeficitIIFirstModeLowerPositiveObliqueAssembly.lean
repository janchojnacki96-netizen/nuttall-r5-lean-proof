import Nuttall.DeficitIIFirstModeReflectedObliqueActual
import Nuttall.DeficitIIGenericArtificialEdgeFlux
import Nuttall.DeficitIActualAuxiliaryAiryModelAngle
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

-- B38's corresponding helper is private.
-- Transport only the dependent center index.

private theorem b39_transport_chart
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
    Chart Q B F F₁ F₂ DD.Z DD.Z₁ σ := by
  cases e
  exact ⟨rfl,C⟩

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual positive oblique of the lower disk.

    The existing calendar produces regular admission.
    The existing model-angle theorem produces the
    exact argument required by B27.

    Common banks and zero flux are obtained before
    completing either adjacent cell. -/
theorem firstMode_lower_positiveOblique_band_before_completion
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
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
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
      Sum.inr (some (Sum.inr (false,some true))))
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
    (hTipY : (G.E false).chart.tip.im ∈ Y)
    (pole : ℂ) :

    let Ax := d8InternalAiryUnitAxis
      (D false)
      (actualInternalAiryDirection
        (actualAuxAiryDirection (some true)))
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

  have hY (y : ℝ) (hy : y ∈ Icc α β) :
      y ∈ Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  have hρ : 0 < ε^8 := by
    rw [←hRad false]
    exact (G.E false).ρ_pos

  have hRho : (G.E false).ρ ≤ G.Q.R := by
    rw [hRad false]
    linarith only [hρ,hρR]

  have hEqual :
      (G.E (!false)).ρ=(G.E false).ρ := by
    simp only [hRad]

  have hTipIm :
      (G.E false).chart.tip.im=
        (if false then b else -b) := by
    simp only [hTipL,cartPoint_im,
      Bool.false_eq_true,if_false]

  have hEnds : χ (-b)=a ∧ χ b=a :=
    ⟨HS.graph.left_end,HS.graph.right_end⟩

  -- Actual inverse certificates required by B27.
  -- No new inverse functions are selected.

  let DU : PhysicalEndpointInverseCertificate
      (cartPoint a b) (Lc true)
      G.Q.R G.Q.S (dlo true) (dhi true) G.Q.K :=
    hTipU ▸ D true

  let DL : PhysicalEndpointInverseCertificate
      (cartPoint a (-b)) (Lc false)
      G.Q.R G.Q.S (dlo false) (dhi false) G.Q.K :=
    hTipL ▸ D false

  obtain ⟨hZU,hCU⟩ :=
    b39_transport_chart hTipU (D true) (C true)

  obtain ⟨hZL,hCL⟩ :=
    b39_transport_chart hTipL (D false) (C false)

  change DU.Z=(D true).Z at hZU
  change DL.Z=(D false).Z at hZL

  have CU : Chart G.Q (cartPoint a b)
      (G.F true) (F₁ true) (F₂ true)
      DU.Z DU.Z₁ 1 := hCU

  have CL : Chart G.Q (cartPoint a (-b))
      (G.F false) (F₁ false) (F₂ false)
      DL.Z DL.Z₁ (-1) := hCL

  have hInvNear' : ∀ᶠ l in 𝓝 (0:ℂ),
      DL.Z (conj l)=conj (DU.Z l) := by
    simpa only [hZU,hZL] using hInvNear

  have hBranch' :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε (DU.Z l)
          (curvedRoot a b χ (DU.Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ) := by
    simpa only [hZU] using hBranch

  -- EXACTLY the B37/B38 geometric producer,
  -- now with tip=false and bank=some true.

  have hAdmission :=
    actual_regular_auxiliary_Airy_axis_physical_admission
      G.E G.Q G.F F₁ F₂ Lc
      (fun tip => (D tip).Z₁)
      D C false (some true)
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

    -- Existing model-angle theorem.
    -- No repeated trigonometric calculation.

    have hAngle :
        (G.F false w).arg=2*Real.pi/3 := by
      simpa only [if_true] using
        (actual_auxiliary_oblique_model_argument
          true hs hFw).2

    -- The complete original source is excluded
    -- by the existing physical-clearance theorem.

    have hSrc :
        w ∉ range (physicalMomentPoint a b χ) :=
      actual_strict_disk_off_old_source_of_K_and_short_clearance
        G.E false hTipL hOut hρb hIn
        hEnds hK (hV false)

    -- B27: analytic literal lower row.
    -- The original coefficient and ell are retained.

    have hAt : AnalyticAt ℂ H w :=
      firstModeStoppedH_lower_positiveOblique_analyticAt
        (q:=q) (h:=h) (R:=R)
        (lam:=lam) (ε:=ε)
        G DU DL CU CL hInvNear'
        c ell hq hd hu HS hI hEven
        hTipL hRad hTube hρR hρS hBranch'
        hIn hSrc hIm hAngle k

    exact ⟨H w,
      hAt.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds,
      hAt.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds⟩

  -- B34: cancel the original upward flux.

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
