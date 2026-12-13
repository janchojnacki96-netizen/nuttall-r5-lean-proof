import Nuttall.DeficitIIFirstModeOldKBandAssembly
import Nuttall.DeficitIIFirstModeShortVerticalBandAssembly
import Nuttall.DeficitIIFirstModeBothPositiveAxesAssembly
import Nuttall.DeficitIIFirstModeLowerObliqueBandAssembly
import Nuttall.DeficitIIFirstModeLowerPositiveObliqueAssembly
import Nuttall.DeficitIIFirstModeLowerNegativeObliqueAssembly

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix Interval ComplexConjugate

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- All nine artificial edge families on ONE
    actual regular sorted height band.

    No native bank, completed face or global
    Cauchy representation is assumed.

    All common artificial banks are conclusions
    of the previously verified physical producers. -/
theorem firstMode_artificial_band_before_completion
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r μ : ℝ}
    {χ χ₂ : ℝ → ℝ} {W : Set ℂ}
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
    (hInv : ∀ z∈ball (0:ℂ) G.Q.S,
      (D false).Z (conj z)=conj ((D true).Z z))
    (hZ : ∀ tip, (G.E tip).chart.Z=(D tip).Z)
    (hChartId : ∀ tip z,
      G.F tip z=Lc tip (z-(G.E tip).chart.tip))
    (hTip : ∀ tip,
      (G.E tip).chart.tip=
        cartPoint a (if tip then b else -b))
    (hRad : ∀ tip, (G.E tip).ρ=ε^8)
    (hOut : ∀ tip,
      (G.E tip).o=if tip then I else -I)
    (hAxisCut : ∀ tip s, s∈Icc 0 G.Q.S →
      (D tip).Z (-(s:ℂ))∈curvedCut b χ)
    (hSingle : ∀ tip : Bool, ∃ v : ℂ,
      curvedCut b χ ∩
        {z : ℂ | ‖z-cartPoint a
          (if tip then b else -b)‖=ε^8}={v})
    (c : Fin p → ℂ) (j : Fin 2)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hq : 0<q) (hu : 0<u)
    (hh : 0<h) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-
      (9/4-2*Real.log 2)))
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hχD : ∀ s∈Ioo (-b) b,
      HasDerivAt χ (deriv χ s) s)
    (hχC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ s∈Ioo (-b) b,
      HasDerivAt (deriv χ) (χ₂ s) s)
    (hEven : ∀ s∈Icc (-b) b, χ (-s)=χ s)
    (hρb : ε^8<b)
    (hTube : ε^8≤r)
    (hdhi : ∀ tip, 0<dhi tip)
    (hC₁ : ∀ tip, 2*dhi tip≤G.Q.C₁)
    (hClip : ∀ tip,
      G.Q.C₁*(G.E tip).ρ≤G.Q.S)
    (hGap : ∀ tip,
      2*(G.E tip).ρ≤
        ‖(G.E tip).chart.tip-
          (G.E (!tip)).chart.tip‖)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hμ : 0<μ)
    (hAxis :
      μ*‖(D true).Z₁ 0‖≤(-(D true).Z₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8)<μ/G.Q.V)
    (hWidth : 2*G.Q.c₁≤G.Q.C₁)
    (hSeam :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (hBranch :
      ∀ l∈closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε ((D true).Z l)
          (curvedRoot a b χ ((D true).Z l))=
            -(4/3:ℂ)*l^(3/2:ℂ))
    {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    {lo hi α β : ℝ}
    (hα : lo<α) (hαβ : α<β) (hβ : β<hi)
    (hDX : ∀ e y, y∈Ioo lo hi →
      HasDerivAt (X e) (X₁ e y) y)
    (hOrd : ∀ y∈Ioo lo hi,
      StrictMono (fun e => X e y))
    (hRow : ∀ (i : Fin n) y, y∈Ioo lo hi →
      cartPoint (X i.castSucc.succ y) y∈
        d8AugmentedHeightParentCarrier
          G.E G.N G.R D G.Q.C₁ b χ (label i))
    (hFib :
      ∀ z∈⋃ k, d8AugmentedHeightParentCarrier
        G.E G.N G.R D G.Q.C₁ b χ k,
        z.im∈Ioo lo hi →
          ∃ e, z.re=X e z.im)
    (Y : Set ℝ)
    (hAvoid : Disjoint (Ioo lo hi) Y)
    (hEndY : -b∈Y ∧ b∈Y)
    (hSeamY : ∀ tip,
      d8ActualStoppedLensSeam G.E G.Q tip∈Y)
    (hLastY : ∀ tip,
      ((G.E tip).chart.tip+
        (G.E tip).o*((ε^8:ℝ):ℂ)).im∈Y)
    (hCircleY : ∀ tip z, z∈curvedCut b χ →
      ‖z-(G.E tip).chart.tip‖=(G.E tip).ρ →
      z.im∈Y)
    (hMiddle : ∀ y∈Icc α β,
      y∈Ioo
        (d8ActualStoppedLensSeam G.E G.Q false)
        (d8ActualStoppedLensSeam G.E G.Q true) →
      let rail := d8ActualStoppedLensMiddleAbscissa
        G.E G.Q (ε^8) χ
      ContinuousAt (rail false) y ∧
      ContinuousAt (rail true) y ∧
      rail false y<χ y ∧ χ y<rail true y)
    (pole : ℂ) :

    let Ax := fun (tip : Bool) (bank : Option Bool) =>
      d8InternalAiryUnitAxis (D tip)
        (actualInternalAiryDirection
          (actualAuxAiryDirection bank))
        G.Q.C₁ (G.E tip).ρ

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp j

    let F := fun l : Fin (n+1) =>
      extendFrom (physicalHorizontalStripFace X α β l) H

    (∀ tip bank z, z∈Ax tip bank →
      ‖z-(G.E tip).chart.tip‖=(G.E tip).ρ →
      z.im∈Y) →

    (∀ tip bank z, z∈Ax tip bank →
      z∈curvedCut b χ → z.im∈Y) →

    (∀ tip bank e z, z∈Ax tip bank →
      z∈actualOriginalVerticalDiskPiece G.E e →
      z.im∈Y) →

    ∀ (i : Fin n)
      (tag : Option (Bool ⊕ (Bool × Option Bool))),
      label i=Sum.inr tag →

      B19cCommonBanks H X i α β ∧

      graphUpward
        (fun z => F i.castSucc z/(z-pole))
        α β (X i.castSucc.succ) (X₁ i.castSucc.succ) -

      graphUpward
        (fun z => F i.succ z/(z-pole))
        α β (X i.succ.castSucc) (X₁ i.succ.castSucc) = 0 := by

  classical
  intro Ax ell H F hSphereY hKY hVY i tag hLabel

  have hρ : 0<ε^8 := by
    rw [←hRad true]
    exact (G.E true).ρ_pos

  have hY (y : ℝ) (hy : y∈Icc α β) :
      y∈Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  have hXC (e : Fin (n+2)) :
      ContinuousOn (X e) (Icc α β) :=
    fun y hy =>
      (hDX e y (hY y hy)).continuousAt.continuousWithinAt

  have hXO (e : Fin (n+2)) :
      ContinuousOn (X e) (Ioo lo hi) :=
    fun y hy =>
      (hDX e y hy).continuousAt.continuousWithinAt

  have hOC (y : ℝ) (hy : y∈Icc α β) :
      StrictMono (fun e => X e y) :=
    hOrd y (hY y hy)

  have hRadius (e : Bool) :
      (G.E e).ρ≤G.Q.R := by
    rw [hRad e]
    linarith only [hρ,hρR]

  have hRadiusB (e : Bool) :
      (G.E e).ρ<b := by
    rwa [hRad e]

  have hEqual (e : Bool) :
      (G.E (!e)).ρ=(G.E e).ρ :=
    (hRad (!e)).trans (hRad e).symm

  have hTipIm (e : Bool) :
      (G.E e).chart.tip.im=
        if e then b else -b := by
    rw [hTip e,cartPoint_im]

  have hTipY (e : Bool) :
      (G.E e).chart.tip.im∈Y := by
    rw [hTipIm e]
    cases e
    · exact hEndY.1
    · exact hEndY.2

  have hInvNear :
      ∀ᶠ l in 𝓝 (0:ℂ),
        (D false).Z (conj l)=conj ((D true).Z l) := by
    have hs : 0<G.Q.S :=
      G.Q.t₀_pos.trans
        (G.Q.t₀_lt_t₁.trans G.Q.t₁_lt_S)
    have hb : ∀ᶠ l : ℂ in 𝓝 (0:ℂ), l ∈ ball (0:ℂ) G.Q.S :=
      isOpen_ball.mem_nhds (mem_ball_self hs)
    exact hb.mono (fun z hz => hInv z hz)

  have CU : Chart G.Q (cartPoint a b)
      (G.F true) (F₁ true) (F₂ true)
      (D true).Z (D true).Z₁ 1 := by
    rw [←show (G.E true).chart.tip=
      cartPoint a b from hTip true]
    exact C true

  have hEnds :=
    And.intro HS.graph.left_end HS.graph.right_end

  -- A single geometric admission for both
  -- upper obliques, from the actual atlas.

  have hUpperPoint (bank : Bool)
      (hl : label i=
        Sum.inr (some (Sum.inr (true,some bank))))
      (y : ℝ) (hy : y∈Icc α β) :

      let w := cartPoint (X i.castSucc.succ y) y

      w∈ball (cartPoint a b) G.Q.R ∧
      G.F true w∈ball (0:ℂ) G.Q.S ∧
      ‖w-(G.E true).chart.tip‖<(G.E true).ρ ∧
      (G.E false).ρ<‖w-(G.E false).chart.tip‖ ∧
      w∉range (physicalMomentPoint a b χ) ∧
      w.im≠0 ∧
      (G.F true w).arg=
        (if bank then 2*Real.pi/3 else -(2*Real.pi/3)) := by

    intro w

    have hwY : w.im∉Y := by
      rw [show w.im=y from cartPoint_im _ _]
      exact fun he =>
        (Set.disjoint_left.mp hAvoid) (hY y hy) he

    have hMem := hRow i y (hY y hy)
    rw [hl] at hMem

    change w∈Ax true (some bank) at hMem

    obtain ⟨s,hs,hsS,hPoint,hFw,hModel,
      hwR,hIn,hOther,hIm,hK,hV⟩ :=
      actual_regular_auxiliary_Airy_axis_physical_admission
        G.E G.Q G.F F₁ F₂ Lc
        (fun e => (D e).Z₁)
        D C true (some bank)
        (b:=b) (χ:=χ) Y
        (hRadius true) (hdhi true)
        (hC₁ true) (hClip true) (hGap true)
        (hEqual true) (hRadiusB true)
        (hTipIm true) (hTipY true)
        (hSphereY true (some bank))
        (hKY true (some bank))
        (hVY true (some bank))
        w hMem hwY

    have hSrc :=
      actual_strict_disk_off_old_source_of_K_and_short_clearance
        G.E true (hTip true) (hOut true)
        (hRadiusB true) hIn hEnds hK (hV true)

    exact ⟨by simpa only [hTip true, if_true] using hwR,
      hModel,hIn,hOther,hSrc,hIm,
      (actual_auxiliary_oblique_model_argument
        bank hs hFw).2⟩

  -- Exhaustive dispatch on the ACTUAL
  -- augmented source index.

  cases tag with

  | none =>

    -- Old curved K: B48.

    exact firstMode_oldK_band_before_completion
      (V:=firstModeLogDomain d)
      G D C hZ hTip hRad hAxisCut hSingle
      c j hq hu hh hd ha hb₂ hDegree hR
      HS hI hχD hχC hχ₂
      (fun s hs => hEven s (Ioo_subset_Icc_self hs))
      hρb (hdhi true) hρR hρS hSmall
      hWidth hSeam
      X X₁ label i hLabel hα hαβ hβ
      hXC hOC (hRow i)
      Y hAvoid hEndY hSeamY hCircleY hMiddle pole

  | some tag =>

    rcases tag with tip|⟨tip,bank⟩

    · -- Both short original verticals: B53.

      exact firstMode_short_vertical_band_before_completion
        G D C hInv hTip hRad hOut
        c j HS hq hu hh hd ha hb₂
        hDegree hR hI hρb hTube (hdhi true)
        hρR hρS hSmall hμ hAxis hAngle
        tip X X₁ label i hLabel
        hα hαβ hβ hXC hOC (hRow i)
        Y hAvoid (hTipY tip) (hLastY tip) pole

    · cases bank with

      | none =>

        -- Both positive axes: B38.

        exact firstMode_positiveAxes_band_before_completion
          G D C hInvNear c ell j hq hd hu HS hI
          hTip hOut hRad hTube hρR hρS hρb
          (hdhi true) hSmall hμ hAxis hAngle hBranch
          tip (hdhi tip) (hC₁ tip)
          (hClip tip) (hGap tip)
          X X₁ label i hLabel hα hαβ hβ
          hDX hOrd (hRow i)
          Y hAvoid (hTipY tip) pole
          (hSphereY tip none)
          (hKY tip none)
          (hVY tip none)

      | some bank =>

        cases tip

        · cases bank

          · -- Lower negative oblique: B40.

            exact firstMode_lower_negativeOblique_band_before_completion
              G D C hInvNear c ell j hq hd hu HS hI
              hEven (hTip true) (hTip false)
              (hOut false) hRad hTube
              (hRadius false) (hRadiusB false)
              (hGap false) (hdhi false)
              (hC₁ false) (hClip false) hBranch
              X X₁ label i hLabel hα hαβ hβ
              hDX hOrd (hRow i) hFib
              Y hAvoid (hTipY false) pole
              (hSphereY false (some false))
              (hKY false (some false))
              (hVY false (some false))

          · -- Lower positive oblique: B39.

            exact firstMode_lower_positiveOblique_band_before_completion
              G D C hInvNear c ell j hq hd hu HS hI
              hEven (hTip true) (hTip false)
              (hOut false) hRad hTube hρR hρS
              (hRadiusB false) (hGap false)
              (hdhi false) (hC₁ false)
              (hClip false) hBranch
              X X₁ label i hLabel hα hαβ hβ
              hDX hOrd (hRow i)
              Y hAvoid (hTipY false) pole
              (hSphereY false (some true))
              (hKY false (some true))
              (hVY false (some true))

        · cases bank

          · -- Upper disk, negative oblique: B36.

            refine firstMode_lowerOblique_band_before_completion
              G D CU c ell j hq hd hu HS hI
              (hTip true) hRad hTube hρR hρS
              (hClip true) hBranch
              X X₁ label i hLabel hα hαβ hβ
              hDX hOrd (hRow i) ?_ pole

            intro y hy

            obtain ⟨_,_,hIn,hOther,hSrc,hIm,_⟩ :=
              hUpperPoint false hLabel y hy

            exact ⟨hIn,hOther,hSrc,hIm⟩

          · -- Upper disk, positive oblique:
            -- B19c + B34, before completion.

            have hBanks : B19cCommonBanks H X i α β := by

              refine firstMode_upperOblique_sorted_common_banks
                G D CU c ell j hq hd hu HS hI
                (hTip true) hRad hTube
                (hdhi true) (hC₁ true)
                (hRadius true) (hChartId true)
                hBranch X i hα hβ hXO hOrd hFib ?_

              intro y hy

              obtain ⟨hw,hModel,hIn,hOther,
                hSrc,hIm,hArg⟩ :=
                hUpperPoint true hLabel y hy

              let w := cartPoint (X i.castSucc.succ y) y

              have hArg' :
                  (G.F true w).arg=2*Real.pi/3 :=
                hArg

              have hMi : 0<(G.F true w).im := by
                by_contra! hn

                have hs :
                    0<Real.sin (2*Real.pi/3) :=
                  Real.sin_pos_of_pos_of_lt_pi
                    (by linarith only [Real.pi_pos])
                    (by linarith only [Real.pi_pos])

                rw [←hArg',Complex.sin_arg] at hs

                exact (not_lt_of_ge
                  (div_nonpos_of_nonpos_of_nonneg
                    hn (norm_nonneg _))) hs

              exact ⟨hw,hModel,hIn,hOther,
                hSrc,hIm,hMi,hArg'⟩

            exact ⟨hBanks,
              native_row_sorted_artificial_edge_flux_zero
                H X X₁ i hαβ hXC hOC pole hBanks⟩

end
end Nuttall.DeficitII
