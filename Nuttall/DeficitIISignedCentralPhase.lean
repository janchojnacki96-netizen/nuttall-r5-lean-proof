import Nuttall.DeficitIICentralPhaseDecay
import Nuttall.DeficitIPhysicalMellinGLevel
import Batteries.Tactic.OpenPrivate

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LocalGDerivative
open Nuttall.DeficitI.EndpointLogDifference
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Topology Interval

noncomputable section

open private sheet_products_of_root
  re_sheetMap_of_one_le
  closedStripRoot_re_nonneg
  orientedG_hasDerivAt_of_sheet
  orientedG_continuousAt
  sheet_log_difference_lt_one
  from Nuttall.DeficitIRightStripPhase

open private log_mul_of_pos_real_parts
  from Nuttall.DeficitIPhysicalMellinGLevel

/-- Positive physical coordinate OR the
actual small endpoint root. -/
def c24BranchGuard (a b u : ℝ) (w : ℂ) : Prop :=
  0 < w.re ∨ ‖closedStripRoot a b w‖ < 2*u

/-- Signed replacement of
closedRightStripPhase_branches.

In particular, no hypothesis 0 ≤ a. -/
theorem c24_closed_branches
    {a b u h : ℝ} {w : ℂ}
    (hu : 0 < u) (hh : 0 < h)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hx : a ≤ w.re)
    (hy : w.im ∈ Icc (-b) b)
    (hg : c24BranchGuard a b u w) :

    let T := closedStripRoot a b w
    let p := rootSheet a u w T
    let m := rootSheet a u w (-T)

    p ∈ Complex.slitPlane ∧
    -m ∈ Complex.slitPlane ∧
    1-p ∈ Complex.slitPlane ∧
    1-m ∈ Complex.slitPlane ∧
    p.re < 1 ∧ m.re < 1 ∧
    (a < w.re → 0 < p.re ∧ m.re < 0) := by

  intro T p m

  obtain ⟨hs,hprod,_⟩ :=
    sheet_products_of_root hu ha hb2
      (closedStripRoot_sq a b w)

  have hpm : p*m ≠ 0 := by
    intro H
    change (u:ℂ)*(p*m) = -(h:ℂ) at hprod
    rw [H,mul_zero,eq_neg_iff_add_eq_zero,
      zero_add] at hprod
    exact (Complex.ofReal_ne_zero.mpr hh.ne') hprod

  have hp0 := left_ne_zero_of_mul hpm
  have hm0 := right_ne_zero_of_mul hpm

  have hT : 0 ≤ T.re :=
    closedStripRoot_re_nonneg hy

  have hmre :
      m.re = (a-w.re-T.re)/(2*u) := by
    unfold m rootSheet
    rw [show 2*(u:ℂ) = ((2*u:ℝ):ℂ)
      by push_cast; ring,Complex.div_ofReal_re]
    simp [Complex.sub_re,Complex.add_re]
    <;> ring

  have hm : m.re ≤ 0 := by
    rw [hmre]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith only [hx,hT]) (by positivity)

  have Hp : p = -((h/u:ℝ):ℂ)*m⁻¹ := by
    have hu0 : (u:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hu.ne'
    push_cast
    field_simp [hu0,hm0]
    linear_combination hprod

  have hp : 0 ≤ p.re := by
    rw [Hp,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.neg_im,
      Complex.ofReal_im,neg_zero,zero_mul,
      sub_zero,Complex.inv_re]
    exact mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (div_nonneg hh.le hu.le))
      (div_nonpos_of_nonpos_of_nonneg hm
        (Complex.normSq_nonneg _))

  have hrel :=
    (sheet_relation_of_products hp0 hm0
      (phaseDenom_product hs hprod)).1

  have hp1 : p.re < 1 := by
    rcases hg with hw | hsmall

    · apply lt_of_not_ge
      intro H
      have hn :=
        re_sheetMap_of_one_le hu.le hh.le H
      rw [← hrel] at hn
      linarith only [hn,hw]

    · have hTre : T.re < 2*u :=
        (Complex.re_le_norm T).trans_lt hsmall

      unfold p rootSheet
      rw [show 2*(u:ℂ) = ((2*u:ℝ):ℂ)
        by push_cast; ring,Complex.div_ofReal_re]
      simp only [Complex.add_re,Complex.sub_re,
        Complex.ofReal_re]
      apply (div_lt_iff₀
        (show 0 < 2*u by positivity)).mpr
      linarith only [hx,hTre]

  have hslit {z : ℂ} (hr : 0 ≤ z.re)
      (hn : z ≠ 0) : z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases hr.eq_or_lt with E | H
    · right
      intro hi
      exact hn (Complex.ext
        (by simpa using E.symm)
        (by simpa using hi))
    · exact Or.inl H

  refine ⟨hslit hp hp0,
    hslit (by simpa using neg_nonneg.mpr hm)
      (neg_ne_zero.mpr hm0),
    Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simp; linarith)),
    Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simp; linarith)),
    hp1,hm.trans_lt (by norm_num),?_⟩

  intro hx'

  have hm' : m.re < 0 := by
    rw [hmre]
    exact div_neg_of_neg_of_pos
      (by linarith only [hx',hT]) (by positivity)

  refine ⟨?_,hm'⟩

  rw [Hp,Complex.mul_re,Complex.neg_re,
    Complex.ofReal_re,Complex.neg_im,
    Complex.ofReal_im,neg_zero,zero_mul,
    sub_zero,Complex.inv_re]

  exact mul_pos_of_neg_of_neg
    (neg_neg_of_pos (div_pos hh hu))
    (div_neg_of_neg_of_pos hm'
      (Complex.normSq_pos.mpr hm0))

/-- Continuity also at the actual endpoint.
No differentiation at zero radicand. -/
theorem c24_closed_phase_continuous
    {a b u h R lam e : ℝ} {w : ℂ}
    (hu : 0 < u) (hh : 0 < h) (hR : 0 < R)
    (ha : a = u-h) (hb2 : b^2 = 4*u*h)
    (hx : a ≤ w.re)
    (hy : w.im ∈ Icc (-b) b)
    (hg : c24BranchGuard a b u w) :
    ContinuousAt
      (closedRightStripPhase a b u h R lam e) w := by

  let T := closedStripRoot a b
  let p (z : ℂ) := rootSheet a u z (T z)
  let m (z : ℂ) := rootSheet a u z (-T z)

  obtain ⟨hpS,hmS,hp1,hm1,_,_,_⟩ :=
    c24_closed_branches hu hh ha hb2 hx hy hg

  have hT : ContinuousAt T w :=
    continuousAt_closedStripRoot
      (a := fun _ : ℂ => a)
      (b := fun _ : ℂ => b)
      (w := fun z : ℂ => z)
      continuousAt_const continuousAt_const
      continuousAt_id hy

  have hlin :
      ContinuousAt (fun z : ℂ => (a:ℂ)-z) w :=
    continuousAt_const.sub continuousAt_id

  have hp : ContinuousAt p w :=
    (hlin.add hT).div_const _

  have hm : ContinuousAt m w :=
    (hlin.add hT.neg).div_const _

  have hG (s : ℂ) (v : ℂ → ℂ)
      (hv : ContinuousAt v w)
      (hvS : s*v w ∈ Complex.slitPlane)
      (hv1 : 1-v w ∈ Complex.slitPlane) :
      ContinuousAt
        (fun z => orientedG u h R lam e s z (v z)) w :=
    orientedG_continuousAt
      (u := fun _ : ℂ => u)
      (h := fun _ : ℂ => h)
      (R := fun _ : ℂ => R)
      (lam := fun _ : ℂ => lam)
      (ε := fun _ : ℂ => e)
      (w := fun z : ℂ => z)
      s continuousAt_const continuousAt_const
      continuousAt_const hR.ne' hh.ne'
      continuousAt_const continuousAt_const
      continuousAt_id hv hvS hv1

  exact
    (hG 1 p hp (by simpa using hpS) hp1).sub
      (hG (-1) m hm (by simpa using hmS) hm1)

/-- Exact signed derivative of the existing
completed right-strip phase. -/
theorem c24_closed_phase_hasDerivAt
    {a b u h R lam e : ℝ} {w : ℂ}
    (hu : 0 < u) (hh : 0 < h) (hR : 0 < R)
    (ha : a = u-h) (hb2 : b^2 = 4*u*h)
    (hs : R = u+h)
    (hl : lam = h*(2/R+e))
    (hx : a < w.re)
    (hy : w.im ∈ Icc (-b) b)
    (hg : c24BranchGuard a b u w) :
    HasDerivAt
      (closedRightStripPhase a b u h R lam e)
      (closedStripRoot a b w *
        phaseM u h R e w) w := by

  let T := closedStripRoot a b
  let p (z : ℂ) := rootSheet a u z (T z)
  let m (z : ℂ) := rootSheet a u z (-T z)

  obtain ⟨hp0,hm0,hpS,hmS,hp1,hm1,_⟩ :=
    c24_closed_branches hu hh ha hb2 hx.le hy hg

  obtain ⟨hsum,hprod,hT⟩ :=
    sheet_products_of_root hu ha hb2
      (closedStripRoot_sq a b w)

  have hDre : 0 < (radicand a b w).re := by
    unfold radicand
    simp [pow_two,Complex.mul_re,Complex.mul_im]
    nlinarith only [
      mul_nonneg (sub_nonneg.mpr hy.2)
        (show 0 ≤ b+w.im by linarith [hy.1]),
      sq_pos_of_pos (sub_pos.mpr hx)]

  have hDs : radicand a b w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hDre)

  have hD := Complex.slitPlane_ne_zero hDs

  have hd : DifferentiableAt ℂ (radicand a b) w := by
    unfold radicand
    fun_prop

  have ht0 : DifferentiableAt ℂ (stripRoot a b) w := by
    unfold stripRoot
    exact ((hd.clog hDs).div_const _).cexp

  have hDEv : ∀ᶠ z : ℂ in 𝓝 w,
      radicand a b z ≠ 0 :=
    hd.continuousAt.eventually_ne hD

  have ht : DifferentiableAt ℂ T w :=
    ht0.congr_of_eventuallyEq
      (hDEv.mono fun z hz => closedStripRoot_eq hz)

  have hlin :
      DifferentiableAt ℂ (fun z : ℂ => (a:ℂ)-z) w :=
    by fun_prop

  have hdp : DifferentiableAt ℂ p w :=
    (hlin.add ht).div_const _

  have hdm : DifferentiableAt ℂ m w :=
    (hlin.add ht.neg).div_const _

  have hpEv : ∀ᶠ z in 𝓝 w, p z ≠ 0 :=
    hdp.continuousAt.eventually_ne
      (Complex.slitPlane_ne_zero hp0)

  have hmEv : ∀ᶠ z in 𝓝 w, m z ≠ 0 :=
    hdm.continuousAt.eventually_ne
      (neg_ne_zero.mp (Complex.slitPlane_ne_zero hm0))

  have hrel : ∀ᶠ z : ℂ in 𝓝 w,
      z = sheetMap u h (p z) ∧
      z = sheetMap u h (m z) := by
    filter_upwards [hpEv,hmEv] with z hp' hm'
    obtain ⟨H₁,H₂,_⟩ :=
      sheet_products_of_root hu ha hb2
        (closedStripRoot_sq a b z)
    exact sheet_relation_of_products hp' hm'
      (phaseDenom_product H₁ H₂)

  have HP :=
    orientedG_hasDerivAt_of_sheet hR hs hl
      (hasDerivAt_id w) hdp.hasDerivAt
      (show (1:ℂ) ≠ 0 by norm_num)
      (show (1:ℂ)*p w ∈ Complex.slitPlane
        by simpa using hp0)
      hpS (hrel.mono fun _ H => H.1)

  have HM :=
    orientedG_hasDerivAt_of_sheet hR hs hl
      (hasDerivAt_id w) hdm.hasDerivAt
      (show (-1:ℂ) ≠ 0 by norm_num)
      (show (-1:ℂ)*m w ∈ Complex.slitPlane
        by simpa using hm0)
      hmS (hrel.mono fun _ H => H.2)

  obtain ⟨hrat,hlog⟩ :=
    sheet_log_difference_lt_one
      hu hp1 hm1 hsum hprod hT

  have H := HP.sub HM

  simp only [one_mul] at H

  change HasDerivAt _
    (sheetRate R e (p w)-sheetRate R e (m w)) w at H

  rw [sheetRate_difference hrat hlog] at H
  exact H

/-- Calibration on the strictly shifted
physical right bank, with signed a. -/
theorem c24_literal_re_calibration
    {a b u h R lam e : ℝ}
    {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hh : 0 < h)
    (hb : 0 < b)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hw : 0 < w.re)
    (hy : w.im ∈ Icc (-b) b)
    (hχ : a ≤ χ w.im)
    (hx : χ w.im < w.re)
    (hsolve :
      2/R = 1+e*(Real.log u+1-
        (9/4-2*Real.log 2))) :

    (c18LiteralPhi a b u h R lam e χ w).re =
      (closedRightStripPhase a b u h R lam e w).re := by

  let T := closedStripRoot a b w
  let p := rootSheet a u w T
  let m := rootSheet a u w (-T)

  have hxa := hχ.trans_lt hx

  obtain ⟨_,_,_,_,hp1,hm1,hstrict⟩ :=
    c24_closed_branches hu hh ha hb2
      hxa.le hy (Or.inl hw)

  obtain ⟨hp,hm⟩ := hstrict hxa

  obtain ⟨hsum,hprod,_⟩ :=
    sheet_products_of_root hu ha hb2
      (closedStripRoot_sq a b w)

  have hAC : (a:ℂ) = (u:ℂ)-(h:ℂ) := by
    exact_mod_cast ha

  have hu0 : (u:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hu.ne'

  have hw0 : w ≠ 0 := by
    intro H
    simp [H] at hw

  have hSumA : (u:ℂ)*(p+m) = (a:ℂ)-w := by
    rw [hAC]
    exact hsum

  have hBoth : (1-p)*(1-m) = w/(u:ℂ) := by
    apply (eq_div_iff hu0).2
    linear_combination hprod-hsum-hAC

  have hNeg : p*(-m) = ((h/u:ℝ):ℂ) := by
    rw [Complex.ofReal_div]
    apply (eq_div_iff hu0).2
    linear_combination -hprod

  have hLp :
      Complex.log (1-p)+Complex.log (1-m) =
        Complex.log w-(Real.log u:ℂ) := by

    have hp' : 0 < (1-p).re := by simp; linarith
    have hm' : 0 < (1-m).re := by simp; linarith

    rw [← log_mul_of_pos_real_parts hp' hm',
      hBoth,div_eq_mul_inv,← Complex.ofReal_inv,
      Complex.log_mul_ofReal _
        (inv_pos.mpr hu) _ hw0,Real.log_inv]

    push_cast <;> ring

  have hLm :
      Complex.log p+Complex.log (-m) =
        ((Real.log (h/u):ℝ):ℂ) := by

    have hm' : 0 < (-m).re := by simpa using neg_pos.mpr hm

    rw [← log_mul_of_pos_real_parts hp hm',
      hNeg,← Complex.ofReal_log
        (div_nonneg hh.le hu.le)]

  have hSolveC :=
    congrArg (fun r : ℝ => (r:ℂ)) hsolve

  push_cast at hSolveC

  have hSum :
      orientedG u h R lam e 1 w p +
        orientedG u h R lam e (-1) w m =
      physicalMellinPotential e w +
        (orientedMellinLevel a u h R lam e : ℂ) := by

    calc
      _ =
        (((2/R-e):ℝ):ℂ)*((u:ℂ)*(p+m)) +
          (2-(e:ℂ)*w)*
            (Complex.log (1-p)+Complex.log (1-m)) -
          (lam:ℂ)*
            (Complex.log p+Complex.log (-m)) +
          2*((lam*Real.log h:ℝ):ℂ) -
          2*((e*h:ℝ):ℂ) := by
        unfold orientedG
        simp only [one_mul,neg_one_mul]
        push_cast <;> ring

      _ = _ := by
        rw [hSumA,hLp,hLm,Real.log_div hh.ne' hu.ne']
        unfold physicalMellinPotential orientedMellinLevel
        rw [Real.log_mul hh.ne' hu.ne']
        push_cast
        linear_combination -w*hSolveC

  have hRoot := c23_right_root hb hy hχ hx

  have hGp :
      orientedG u h R lam e 1 w p =
        localG u h R lam e w p := by
    simp [orientedG,localG]

  have hPhase :
      c18LiteralPhi a b u h R lam e χ w =
        closedRightStripPhase a b u h R lam e w +
          (lam:ℂ)*(Real.pi:ℂ)*I := by

    unfold c18LiteralPhi c14Phase c18LiteralG
      closedRightStripPhase

    rw [hRoot]

    change
      2*localG u h R lam e w p -
        physicalMellinPotential e w -
        calibratedMellinLevel a u h R lam e =
      orientedG u h R lam e 1 w p -
        orientedG u h R lam e (-1) w m +
        (lam:ℂ)*(Real.pi:ℂ)*I

    rw [← hGp]
    unfold calibratedMellinLevel
    linear_combination hSum

  rw [hPhase]
  simp [Complex.mul_re,Complex.mul_im]

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c24_closed_branches
#print axioms Nuttall.DeficitII.c24_closed_phase_continuous
#print axioms Nuttall.DeficitII.c24_closed_phase_hasDerivAt
#print axioms Nuttall.DeficitII.c24_literal_re_calibration
