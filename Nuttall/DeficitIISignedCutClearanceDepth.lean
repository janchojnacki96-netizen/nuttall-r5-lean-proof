import Nuttall.DeficitIISignedGluedCut
import Nuttall.DeficitIISignedContourAdapter
import Nuttall.DeficitIPhysicalCutClearance
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedGraphComplement
open Nuttall.DeficitI.PhysicalCutClearance
open scoped NNReal

noncomputable section

set_option autoImplicit false

/-- Clearance and depth of the SAME glued
    physical cut from A42.

    The central strip supplies clearance
    independently of the size of the
    global Lipschitz constant.

    Only the parameter neighborhood is
    reduced. No new graph is chosen. -/
abbrev A43SignedCutReceipt (regular : Bool) : Prop :=

    ∃ δ > 0, ∃ c > 0, ∃ X > 0,
    ∃ J > 0, ∃ ρ > 0,

    ∀ {e lam : ℝ}
      (S : TempoA16Saddle e lam),

      0 ≤ e →
      e ≤ 1 →
      384*|S.a| ≤ e →
      dist (a18Parameters S) a18P0 < ρ →

      δ ≤ S.b ∧

      ∃ f : ℝ → ℝ,

        (f (-S.b) = S.a ∧ f S.b = S.a) ∧

        ContinuousOn f (Icc (-S.b) S.b) ∧

        PhysicalCutGeometry
          S.a δ (X+3) (curvedCut S.b f) ∧

        (∀ x ∈ Icc (-S.b) S.b,
          ∀ y ∈ Icc (-S.b) S.b,
            |f y-f x| ≤ J*|y-x|) ∧

        D68CutTail regular S.b f (∀ y ∈ Icc (-S.b) S.b,

          f y ∈ Icc S.a X ∧

          boundaryRePhase
            S.a S.b S.u S.h S.R lam e
            (f y) y = 0 ∧

          c*(S.b-|y|) ≤ f y-S.a)

theorem a43_uniform_signed_cut_clearance_depth_core (regular : Bool) :
    A43SignedCutReceipt regular := by

  -- A42: actual common glued selector.

  obtain ⟨T,mx,my,V,B,τ,η,θ,ℓ,X,ρ,
    hT,hmx,hmy,hV,hB,
    hτ,hη,hηG,hηr,
    hθ,hθ1,hℓ,hℓX,hρ,hJ,hData⟩ :=
    a42_uniform_glued_signed_cut_regular

  let m := mx/V
  let L := V/my

  let m₀ := ℓ^2/(3*(X^2+9))

  let C :=
    ((X+7)*(3/(min ℓ (1/2:ℝ))))/m₀

  let J := max L C

  let δ := min ℓ (1-θ)
  let c := min m (ℓ/6)

  -- Recover the A32 small-a guard,
  -- without changing the A42 graph.

  let ρ' := min ρ (ℓ/2)

  have hm : 0 < m :=
    div_pos hmx hV

  have hδ : 0 < δ :=
    lt_min hℓ (sub_pos.mpr hθ1)

  have hc : 0 < c :=
    lt_min hm (by positivity)

  have hX : 0 < X :=
    hℓ.trans hℓX

  have hρ' : 0 < ρ' :=
    lt_min hρ (half_pos hℓ)

  refine ⟨δ,hδ,c,hc,X,hX,J,hJ,
    ρ',hρ',?_⟩

  intro e lam S he he1 hbudget hNear

  have hNear₀ :
      dist (a18Parameters S) a18P0 < ρ :=
    hNear.trans_le (min_le_left _ _)

  have hNearℓ :
      dist (a18Parameters S) a18P0 ≤ ℓ/2 :=
    hNear.le.trans (min_le_right _ _)

  have ha : |S.a| ≤ ℓ/2 := by

    have H :=
      (dist_pi_le_iff (half_pos hℓ).le).mp
        hNearℓ 0

    simpa [a18Parameters,a18P0,Real.dist_eq]
      using H

  obtain ⟨_,_,_,hb1,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hδb : δ ≤ S.b := by

    apply (min_le_right ℓ (1-θ)).trans

    linarith only [hθ,hb1]

  obtain ⟨hηb,hOverlap,
    γlo,vlo,wlo,γhi,vhi,whi,
    Glo,Ghi,
    hEndLo,hEndHi,hCollars,hCentralEq,
    hTipLo,hTipHi,hCut,hLip,hEven,hDeriv⟩ :=
    hData S he he1 hbudget hNear₀

  -- Exactly the A42 selector.

  let χ := a33CentralGraph S ℓ X
  let d := (S.b*θ+η)/2

  let f :=
    a28SharedSelector S.b d Glo.X Ghi.X χ

  -- The central selector never lies
  -- below the common positive anchor.

  have hχlower (y : ℝ) : ℓ ≤ χ y := by

    classical

    change ℓ ≤ a33CentralGraph S ℓ X y

    unfold a33CentralGraph

    split

    · rename_i H
      exact H.choose_spec.1.1.le

    · exact le_rfl

  have hMiddle :
      ∀ y ∈ Ioo
          (-(S.b*(1-θ))) (S.b*(1-θ)),
        ℓ ≤ f y := by

    intro y hy

    have E : f y = χ y :=
      hCentralEq hy

    rw [E]

    exact hχlower y

  -- A42 Lipschitz implies continuity.

  have hLipOn :
      LipschitzOnWith
        (⟨J,hJ.le⟩ : ℝ≥0)
        f (Icc (-S.b) S.b) := by

    apply lipschitzOnWith_iff_dist_le_mul.mpr

    intro x hx y hy

    rw [Real.dist_eq, Real.dist_eq]
    change |f x - f y| ≤ J * |x - y|
    exact hLip y hy x hx

  have hCont :
      ContinuousOn f (Icc (-S.b) S.b) :=
    hLipOn.continuousOn

  -- PhysicalCutGeometry for the SAME cut.

  have hGeometry :
      PhysicalCutGeometry
        S.a δ (X+3) (curvedCut S.b f) := by

    refine ⟨?_,?_,?_⟩

    · rw [curvedCut_eq_horizontalGraph]

      exact isCompact_horizontalGraph hCont

    · refine ⟨cartPoint (f 0) 0,?_⟩

      change
        (cartPoint (f 0) 0).im ∈
          Icc (-S.b) S.b ∧
        (cartPoint (f 0) 0).re =
          f (cartPoint (f 0) 0).im

      rw [cartPoint_re,cartPoint_im]

      exact
        ⟨⟨by linarith [S.b_pos],
          S.b_pos.le⟩,rfl⟩

    · intro w hw

      change
        w.im ∈ Icc (-S.b) S.b ∧
        w.re = f w.im at hw

      have hRange :=
        (hCut w.im hw.1).1

      have hRe : S.a ≤ w.re := by

        rw [hw.2]

        exact hRange.1

      -- Either a positive horizontal gap
      -- or a positive vertical gap.

      have hClear : δ ≤ ‖w‖ := by

        by_cases H :
            w.im ∈ Ioo
              (-(S.b*(1-θ))) (S.b*(1-θ))

        · have hMid := hMiddle w.im H

          calc
            δ ≤ ℓ := min_le_left _ _
            _ ≤ f w.im := hMid
            _ = w.re := hw.2.symm
            _ ≤ ‖w‖ := Complex.re_le_norm w

        · have hIm :
              S.b*(1-θ) ≤ |w.im| := by

            by_contra! E

            exact H (abs_lt.mp E)

          have hBθ :
              1-θ ≤ S.b*(1-θ) := by

            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right
                hb1 (sub_nonneg.mpr hθ1.le)

          calc
            δ ≤ 1-θ := min_le_right _ _
            _ ≤ S.b*(1-θ) := hBθ
            _ ≤ |w.im| := hIm
            _ ≤ ‖w‖ := Complex.abs_im_le_norm w

      have hReAbs : |w.re| ≤ X := by

        apply abs_le.mpr

        constructor

        · linarith only [
            hRe,(abs_le.mp ha).1,
            hℓ,hℓX]

        · rw [hw.2]

          exact hRange.2

      have hNorm : ‖w‖ ≤ X+3 :=

        (Complex.norm_le_abs_re_add_abs_im w).trans
          (add_le_add hReAbs
            ((abs_le.mpr hw.1).trans hb3))

      exact ⟨hRe,hClear,hNorm⟩

  -- Uniform depth on both collars and
  -- the remaining central strip.

  have hDepth :
      ∀ y ∈ Icc (-S.b) S.b,
        c*(S.b-|y|) ≤ f y-S.a := by

    intro y hy

    let t := S.b-|y|

    have ht₀ : 0 ≤ t :=
      sub_nonneg.mpr (abs_le.mpr hy)

    change c*t ≤ f y-S.a

    by_cases ht : t < η

    · -- The actual endpoint collar.

      have hti : t ∈ Ico 0 η :=
        ⟨ht₀,ht⟩

      have htC : t ∈ Icc 0 η :=
        ⟨ht₀,ht.le⟩

      have hCollar := hCollars t hti

      have hLower : S.a+m*t ≤ f y := by

        rcases le_or_gt 0 y with hp | hn

        · -- Upper endpoint: y = b-t.

          have E : S.b-t = y := by

            dsimp [t]
            rw [abs_of_nonneg hp]
            ring

          have H := hCollar.2

          rw [E] at H
          change f y = Ghi.X t at H
          rw [H]

          exact (hEndHi t htC).1

        · -- Lower endpoint: y = -b+t.

          have E : -S.b+t = y := by

            dsimp [t]
            rw [abs_of_neg hn]
            ring

          have H := hCollar.1

          rw [E] at H
          change f y = Glo.X t at H
          rw [H]

          exact (hEndLo t htC).1

      have hcm : c*t ≤ m*t :=
        mul_le_mul_of_nonneg_right
          (min_le_left _ _) ht₀

      linarith only [hLower,hcm]

    · -- Outside both short endpoint collars.

      have hFar : η ≤ S.b-|y| :=
        le_of_not_gt ht

      have hyMid :
          y ∈ Ioo
            (-(S.b*(1-θ))) (S.b*(1-θ)) := by

        exact ⟨
          by nlinarith only [
            hFar,hOverlap,neg_abs_le y],
          by nlinarith only [
            hFar,hOverlap,le_abs_self y]⟩

      have hMid := hMiddle y hyMid

      have ht3 : t ≤ 3 := by

        dsimp [t]

        linarith only [hb3,abs_nonneg y]

      have hct : c*t ≤ (ℓ/6)*3 :=
        mul_le_mul
          (min_le_right _ _)
          ht3 ht₀ (by positivity)

      linarith only [
        hct,hMid,(abs_le.mp ha).2]

  have hFinal : ∀ y ∈ Icc (-S.b) S.b,
      f y ∈ Icc S.a X ∧
      boundaryRePhase S.a S.b S.u S.h S.R lam e (f y) y = 0 ∧
      c*(S.b-|y|) ≤ f y-S.a := by
    intro y hy
    exact ⟨(hCut y hy).1,(hCut y hy).2,hDepth y hy⟩
  refine ⟨hδb,f,⟨hTipLo,hTipHi⟩,hCont,hGeometry,hLip,?_⟩
  cases regular with
  | false => exact hFinal
  | true => exact ⟨hFinal,hEven,hDeriv⟩

theorem a43_uniform_signed_cut_clearance_depth : A43SignedCutReceipt false :=
  a43_uniform_signed_cut_clearance_depth_core false

theorem a43_uniform_signed_cut_clearance_depth_regular : A43SignedCutReceipt true :=
  a43_uniform_signed_cut_clearance_depth_core true

end
end Nuttall.DeficitII
