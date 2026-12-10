import Nuttall.DeficitILowerEndpointGraph
import Nuttall.DeficitILocalGDerivative
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The holomorphic normalization of the physical phase on the open right strip.
On crossing the real axis the logarithm of the negative sheet must be
normalized as `log (-q)`; its real part and derivative are unchanged. -/
namespace Nuttall.DeficitI.RightStripPhase

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.EndpointNegativeRay
open Nuttall.DeficitI.EndpointLogDifference
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LocalGDerivative
open scoped Interval Topology

noncomputable section

def plusSheet (a b u : ℝ) (w : ℂ) : ℂ :=
  rootSheet a u w (stripRoot a b w)

def minusSheet (a b u : ℝ) (w : ℂ) : ℂ :=
  rootSheet a u w (-stripRoot a b w)

/-- The only normalization occurs inside the final logarithm. -/
def orientedG (u h R lam ε : ℝ) (s w p : ℂ) : ℂ :=
  (((2/R-ε)*u : ℝ):ℂ)*p +
  (2-(ε:ℂ)*w)*Complex.log (1-p) -
  (lam:ℂ)*Complex.log (s*p) +
  (lam*Real.log h : ℝ) - (ε*h : ℝ)

def rightStripPhase (a b u h R lam ε : ℝ) (w : ℂ) : ℂ :=
  orientedG u h R lam ε 1 w (plusSheet a b u w) -
  orientedG u h R lam ε (-1) w (minusSheet a b u w)

theorem rightStripPhase_re_eq_local (a b u h R lam ε : ℝ) (w : ℂ) :
    (rightStripPhase a b u h R lam ε w).re =
      (rightLocalPhase a b u h R lam ε w).re := by
  simp [rightStripPhase, plusSheet, minusSheet, orientedG, rightLocalPhase,
    rootSheet, localG, sub_eq_add_neg, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.log_re]

private theorem sheet_products_of_root {a b u h : ℝ} {w T : ℂ}
    (hu : 0 < u) (ha : a = u-h) (hb2 : b^2 = 4*u*h) (hT : T^2 = radicand a b w) :
    let p := rootSheet a u w T
    let q := rootSheet a u w (-T)
    (u:ℂ)*(p+q) = (u:ℂ)-(h:ℂ)-w ∧
    (u:ℂ)*(p*q) = -(h:ℂ) ∧ (u:ℂ)*(p-q) = T := by
  intro p q
  have hu0 : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have haC : (a:ℂ) = (u:ℂ)-(h:ℂ) := by exact_mod_cast ha
  have hbC : (b:ℂ)^2 = 4*(u:ℂ)*(h:ℂ) := by exact_mod_cast hb2
  change T ^ 2 = (w-(a:ℂ))^2 + (b:ℂ)^2 at hT
  dsimp only [p, q, rootSheet]
  refine ⟨?_, ?_, ?_⟩
  · rw [haC]
    field_simp [hu0] <;> ring
  · field_simp [hu0]
    rw [hbC] at hT
    linear_combination -(hT)
  · field_simp [hu0] <;> ring

theorem sheet_products {a b u h : ℝ} {w : ℂ}
    (hu : 0 < u) (ha : a = u-h) (hb2 : b^2 = 4*u*h) (hy : w.im ∈ Ioo (-b) b) :
    let T := stripRoot a b w
    let p := plusSheet a b u w
    let q := minusSheet a b u w
    (u:ℂ)*(p+q) = (u:ℂ)-(h:ℂ)-w ∧
    (u:ℂ)*(p*q) = -(h:ℂ) ∧ (u:ℂ)*(p-q) = T :=
  sheet_products_of_root hu ha hb2 (stripRoot_data hy).1

private theorem re_sheetMap_of_one_le {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    {p : ℂ} (hp : 1 ≤ p.re) : (sheetMap u h p).re ≤ 0 := by
  have hp0 : p ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hp
    norm_num at hp
  have H : (sheetMap u h p).re = u*(1-p.re)+h*(p⁻¹.re-1) := by
    have Hc : sheetMap u h p = (u:ℂ)*(1-p)+(h:ℂ)*(p⁻¹-1) := by
      unfold sheetMap
      field_simp [hp0]
    rw [Hc]
    simp [Complex.add_re,Complex.mul_re,Complex.sub_re]
  have hip : p⁻¹.re ≤ 1 := by
    rw [Complex.inv_re,div_le_one (Complex.normSq_pos.mpr hp0),Complex.normSq_apply]
    nlinarith only [mul_nonneg (show 0 ≤ p.re by linarith) (sub_nonneg.mpr hp), sq_nonneg p.im]
  rw [H]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu (by linarith))
    (mul_nonpos_of_nonneg_of_nonpos hh (by linarith))

/-- The selected logarithms stay strictly on their own principal branches. -/
theorem sheet_re_clearance {a b u h : ℝ} {w : ℂ}
    (ha0 : 0≤a) (hu : 0<u) (hh : 0<h)
    (ha : a=u-h) (hb2 : b^2=4*u*h)
    (hx : a<w.re) (hy : w.im∈Ioo (-b) b) :
    let p := plusSheet a b u w
    let q := minusSheet a b u w
    0<p.re ∧ p.re<1 ∧ q.re<0 := by
  intro p q
  obtain ⟨hs,hpQ,_⟩ := sheet_products hu ha hb2 hy
  have hq : q.re<0 := by
    have hT := (stripRoot_data (a:=a) hy).2
    unfold q minusSheet rootSheet
    rw [show (2*(u:ℂ)) = ((2*u:ℝ):ℂ) by push_cast; ring,Complex.div_ofReal_re]
    simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.neg_re]
    exact div_neg_of_neg_of_pos (by linarith only [hx,hT]) (by positivity)
  have hq0 : q ≠ 0 := by intro E; rw [E,Complex.zero_re] at hq; linarith
  have Hp : p = -((h/u:ℝ):ℂ)*q⁻¹ := by
    have hu0 : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    push_cast
    field_simp [hu0,hq0]
    linear_combination hpQ
  have hp : 0<p.re := by
    rw [Hp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero,Complex.inv_re]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos hh hu))
      (div_neg_of_neg_of_pos hq (Complex.normSq_pos.mpr hq0))
  have hp0 : p ≠ 0 := by intro E; rw [E,Complex.zero_re] at hp; linarith
  have hrel := (sheet_relation_of_products hp0 hq0 (phaseDenom_product hs hpQ)).1
  refine ⟨hp,lt_of_not_ge ?_,hq⟩
  intro H
  have hn := re_sheetMap_of_one_le hu.le hh.le H
  rw [← hrel] at hn
  linarith only [hn,ha0,hx]

private theorem strip_segment_mem_slitPlane {p : ℂ} {t : ℝ} (hp : p.re<1)
    (ht : t∈Icc (0:ℝ) 1) : 1-(t:ℂ)*p∈Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rcases ht.1.eq_or_lt with E|H
  · rw [← E]; simp
  · exact sub_pos.mpr ((mul_lt_mul_of_pos_left hp H).trans_le (by simpa using ht.2))

private theorem strip_segment_log_hasDerivAt {p : ℂ} {t : ℝ}
    (hp : p.re<1) (ht : t∈Icc (0:ℝ) 1) :
    HasDerivAt (fun s : ℝ => Complex.log (1-(s:ℂ)*p)) ((1-(t:ℂ)*p)⁻¹*(-p)) t := by
  have hd : HasDerivAt (fun s : ℝ => 1-(s:ℂ)*p) (-p) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp).mul_const p).const_sub (1:ℂ)
  exact (Complex.hasDerivAt_log (strip_segment_mem_slitPlane hp ht)).comp t hd

/-- The branch-clearance variant of the endpoint log difference; the full
strip includes points with `p.re > 1/2`. -/
private theorem sheet_log_difference_lt_one
    {u h : ℝ} {w p q T : ℂ}
    (hu : 0 < u)
    (hp : p.re < 1)
    (hq : q.re < 1)
    (hsum :
      (u:ℂ)*(p+q) = (u:ℂ)-(h:ℂ)-w)
    (hprod :
      (u:ℂ)*(p*q) = -(h:ℂ))
    (hT : (u:ℂ)*(p-q) = T) :
    p/(1-p)-q/(1-q) = T/w ∧
    Complex.log (1-p)-Complex.log (1-q) =
      -T*(∫ t in (0:ℝ)..1,
        (phaseDenom u h w t)⁻¹) := by

  have hu0 : (u:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hu.ne'

  have hp0 (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      1-(t:ℂ)*p ≠ 0 :=
    Complex.slitPlane_ne_zero
      (strip_segment_mem_slitPlane hp ht)

  have hq0 (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      1-(t:ℂ)*q ≠ 0 :=
    Complex.slitPlane_ne_zero
      (strip_segment_mem_slitPlane hq ht)

  have hD (t : ℝ) :=
    phaseDenom_product hsum hprod t

  have hD0 (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      phaseDenom u h w t ≠ 0 := by
    rw [← hD t]
    exact mul_ne_zero
      (mul_ne_zero hu0 (hp0 t ht))
      (hq0 t ht)

  have hc : ContinuousOn
      (phaseDenom u h w)
      (Icc (0:ℝ) 1) := by
    unfold phaseDenom
    fun_prop

  have hi : IntervalIntegrable
      (fun t => (phaseDenom u h w t)⁻¹)
      volume 0 1 :=
    (hc.inv₀ hD0).intervalIntegrable_of_Icc
      (by norm_num)

  constructor

  · have hp1 : 1-p ≠ 0 := by
      simpa using hp0 1 (by norm_num)

    have hq1 : 1-q ≠ 0 := by
      simpa using hq0 1 (by norm_num)

    have hw :
        (u:ℂ)*(1-p)*(1-q) = w := by
      simpa [phaseDenom] using hD 1

    rw [← hw, ← hT]
    field_simp [hu0, hp1, hq1] <;> ring

  · have hd : ∀ t ∈ uIcc (0:ℝ) 1,
        HasDerivAt
          (fun s : ℝ =>
            Complex.log (1-(s:ℂ)*p) -
              Complex.log (1-(s:ℂ)*q))
          (-T*(phaseDenom u h w t)⁻¹) t := by

      intro t ht
      rw [uIcc_of_le
        (by norm_num : (0:ℝ) ≤ 1)] at ht

      have H :=
        (strip_segment_log_hasDerivAt hp ht).sub
          (strip_segment_log_hasDerivAt hq ht)

      have he :
          (1-(t:ℂ)*p)⁻¹*(-p) -
            (1-(t:ℂ)*q)⁻¹*(-q) =
          -T*(phaseDenom u h w t)⁻¹ := by

        rw [← hD t, ← hT]
        field_simp
          [hu0, hp0 t ht, hq0 t ht] <;> ring

      rw [he] at H
      exact H

    have HFTC :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        hd (hi.const_mul (-T))

    rw [intervalIntegral.integral_const_mul]
      at HFTC

    simpa only [
      Complex.ofReal_zero, Complex.ofReal_one,
      zero_mul, one_mul, sub_zero,
      Complex.log_one, sub_self]
      using HFTC.symm


private theorem orientedG_hasDerivAt_of_sheet
    {u h R lam ε : ℝ}
    {w p : ℂ → ℂ} {v dw dp s : ℂ}
    (hR : 0 < R)
    (hRsum : R = u+h)
    (hlam : lam = h*(2/R+ε))
    (hw : HasDerivAt w dw v)
    (hp : HasDerivAt p dp v)
    (hs0 : s ≠ 0)
    (hpS : s * p v ∈ Complex.slitPlane)
    (hp₁S : 1-p v ∈ Complex.slitPlane)
    (hrel :
      w =ᶠ[𝓝 v] (fun z => sheetMap u h (p z))) :
    HasDerivAt
      (fun z => orientedG u h R lam ε s (w z) (p z))
      (dw*sheetRate R ε (p v)) v := by

  have hp0 : p v ≠ 0 := by
    intro J
    exact Complex.slitPlane_ne_zero hpS (by simp [J])
  have hp₁ := Complex.slitPlane_ne_zero hp₁S

  -- Differentiate w = W(p).
  have hW :=
    (sheetMap_hasDerivAt
      (u := u) (h := h) hp0).comp v hp

  have hW' := hW.congr_of_eventuallyEq hrel

  have hchain :
      dw = (-(u:ℂ)-(h:ℂ)/(p v)^2)*dp :=
    hw.unique hW'

  -- Each logarithm uses its own verified branch.
  have hlogp : HasDerivAt (fun z => Complex.log (s*p z)) ((p v)⁻¹*dp) v := by
    have H := (Complex.hasDerivAt_log hpS).comp v (hp.const_mul s)
    have E : (s * p v)⁻¹ * (s * dp) = (p v)⁻¹*dp := by
      rw [mul_inv]
      field_simp [hs0,hp0]
    rw [E] at H
    exact H

  have hlog₁ :=
    (Complex.hasDerivAt_log hp₁S).comp v
      (hp.const_sub (1:ℂ))

  let C : ℂ := (((2/R-ε)*u : ℝ):ℂ)

  have H :=
    (((hp.const_mul C).add
      (((hw.const_mul (ε:ℂ)).const_sub (2:ℂ)).mul hlog₁)).sub
      (hlogp.const_mul (lam:ℂ))).add_const ((lam*Real.log h : ℝ):ℂ)

  have H' := H.sub_const ((ε*h : ℝ):ℂ)

  have hraw : HasDerivAt
      (fun z => orientedG u h R lam ε s (w z) (p z))
      (C*dp +
        (-(ε:ℂ)*dw*Complex.log (1-p v) +
          (2-(ε:ℂ)*w v)*
            ((1-p v)⁻¹*(-dp))) -
        (lam:ℂ)*((p v)⁻¹*dp)) v := by

    convert H' using 1 <;>
      simp only [orientedG, C, Pi.add_def,
        Pi.sub_def, Pi.mul_def,
        Function.comp_apply] <;> ring

  have hstat :=
    stationary_coefficient
      hR hRsum hlam hp0 hp₁
      hrel.eq_of_nhds

  have he :
      C*dp +
        (-(ε:ℂ)*dw*Complex.log (1-p v) +
          (2-(ε:ℂ)*w v)*
            ((1-p v)⁻¹*(-dp))) -
        (lam:ℂ)*((p v)⁻¹*dp) =
      dw*sheetRate R ε (p v) := by

    calc
      _ = (C -
          (2-(ε:ℂ)*w v)/(1-p v) -
          (lam:ℂ)/(p v))*dp -
          (ε:ℂ)*dw*Complex.log (1-p v) := by
        simp only [div_eq_mul_inv]
        ring

      _ = (((2/R : ℝ):ℂ)*
          (p v/(1-p v))) *
          ((-(u:ℂ)-(h:ℂ)/(p v)^2)*dp) -
          (ε:ℂ)*dw*Complex.log (1-p v) := by
        dsimp [C]
        rw [hstat]
        ring

      _ = _ := by
        rw [← hchain]
        unfold sheetRate
        ring

  rw [he] at hraw
  exact hraw


/-- Completion of the right-hand square root at both tips. In contrast
to `exp (log D / 2)`, complex power is zero at the zero radicand. -/
def closedStripRoot (a b : ℝ) (w : ℂ) : ℂ :=
  radicand a b w ^ ((1/2:ℝ):ℂ)

theorem closedStripRoot_sq (a b : ℝ) (w : ℂ) :
    closedStripRoot a b w ^ 2 = radicand a b w := by
  unfold closedStripRoot
  by_cases h : radicand a b w = 0
  · rw [h,Complex.zero_cpow (by norm_num)]
    norm_num
  · rw [Complex.cpow_def_of_ne_zero h,pow_two,← Complex.exp_add,
      show Complex.log (radicand a b w)*((1/2:ℝ):ℂ)+
        Complex.log (radicand a b w)*((1/2:ℝ):ℂ) =
        Complex.log (radicand a b w) by push_cast; ring,Complex.exp_log h]

theorem closedStripRoot_eq {a b : ℝ} {w : ℂ} (h : radicand a b w≠0) :
    closedStripRoot a b w = stripRoot a b w := by
  rw [closedStripRoot,stripRoot,Complex.cpow_def_of_ne_zero h]
  congr 1
  push_cast
  ring

theorem closedStripRoot_eq_stripRoot {a b : ℝ} {w : ℂ}
    (hy : w.im∈Ioo (-b) b) : closedStripRoot a b w = stripRoot a b w :=
  closedStripRoot_eq (Complex.slitPlane_ne_zero
    (Complex.mem_slitPlane_iff.mpr (Or.inl (radicand_re_pos (a:=a) hy))))

/-- Joint continuity, including the two tips of every parameter. -/
theorem continuousAt_closedStripRoot {ι : Type*} [TopologicalSpace ι] {i : ι}
    {a b : ι→ℝ} {w : ι→ℂ} (ha : ContinuousAt a i) (hb : ContinuousAt b i)
    (hw : ContinuousAt w i) (hy : (w i).im∈Icc (-b i) (b i)) :
    ContinuousAt (fun j => closedStripRoot (a j) (b j) (w j)) i := by
  have hD : ContinuousAt (fun j => radicand (a j) (b j) (w j)) i := by
    unfold radicand
    fun_prop
  have hRe : 0≤(radicand (a i) (b i) (w i)).re := by
    unfold radicand
    simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,mul_zero,sub_zero]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (show 0≤b i+(w i).im by linarith [hy.1]),
      sq_nonneg ((w i).re-a i)]
  have H := Complex.continuousAt_cpow_const_of_re_pos (w:=((1/2:ℝ):ℂ))
    (Or.inl hRe) (by norm_num)
  exact H.comp (f:=fun j => radicand (a j) (b j) (w j)) hD

/-- The modified root only changes the isolated completed endpoints on
the closed strip. No imaginary phase period is fixed by this definition. -/
def closedRightStripPhase (a b u h R lam ε : ℝ) (w : ℂ) : ℂ :=
  orientedG u h R lam ε 1 w (rootSheet a u w (closedStripRoot a b w)) -
  orientedG u h R lam ε (-1) w (rootSheet a u w (-closedStripRoot a b w))

theorem closedRightStripPhase_eq {a b u h R lam ε : ℝ} {w : ℂ}
    (hy : w.im∈Ioo (-b) b) :
    closedRightStripPhase a b u h R lam ε w = rightStripPhase a b u h R lam ε w := by
  simp [closedRightStripPhase,rightStripPhase,plusSheet,minusSheet,
    closedStripRoot_eq_stripRoot hy]

theorem closedRightStripPhase_re_eq_zero_of_tip {a b u h R lam ε : ℝ} {w : ℂ}
    (hzero : radicand a b w = 0) : (closedRightStripPhase a b u h R lam ε w).re = 0 := by
  simp [closedRightStripPhase,closedStripRoot,hzero,Complex.zero_cpow (by norm_num :
    ((1/2:ℝ):ℂ)≠0),orientedG,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.log_re]


private theorem closedStripRoot_re_nonneg {a b : ℝ} {w : ℂ}
    (hy : w.im∈Icc (-b) b) : 0≤(closedStripRoot a b w).re := by
  by_cases h : radicand a b w = 0
  · simp [closedStripRoot,h,Complex.zero_cpow (by norm_num : ((1/2:ℝ):ℂ)≠0)]
  have hre : 0≤(radicand a b w).re := by
    unfold radicand
    simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,mul_zero,sub_zero]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (show 0≤b+w.im by linarith [hy.1]),
      sq_nonneg (w.re-a)]
  rw [closedStripRoot_eq h,stripRoot,Complex.exp_re,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
    Complex.div_ofReal_im,Complex.log_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [Complex.neg_pi_lt_arg (radicand a b w)],
      by linarith only [Complex.arg_le_pi (radicand a b w)]⟩)

private theorem re_sheetMap_of_one_le_strict {u h : ℝ} (hu : 0 < u) (hh : 0 < h)
    {p : ℂ} (hp : 1 ≤ p.re) (hne : p≠1) : (sheetMap u h p).re < 0 := by
  have hp0 : p ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hp
    norm_num at hp
  have H : (sheetMap u h p).re = u*(1-p.re)+h*(p⁻¹.re-1) := by
    have Hc : sheetMap u h p = (u:ℂ)*(1-p)+(h:ℂ)*(p⁻¹-1) := by
      unfold sheetMap
      field_simp [hp0]
    rw [Hc]
    simp [Complex.add_re,Complex.mul_re,Complex.sub_re]
  have hip : p⁻¹.re ≤ 1 := by
    rw [Complex.inv_re,div_le_one (Complex.normSq_pos.mpr hp0),Complex.normSq_apply]
    nlinarith only [mul_nonneg (show 0 ≤ p.re by linarith) (sub_nonneg.mpr hp), sq_nonneg p.im]
  rw [H]
  rcases hp.eq_or_lt with E|hp'
  · have him : p.im≠0 := by
      intro hi
      apply hne
      exact Complex.ext (by simpa using E.symm) (by simpa using hi)
    have hip' : p⁻¹.re < 1 := by
      rw [Complex.inv_re,div_lt_one (Complex.normSq_pos.mpr hp0),Complex.normSq_apply]
      nlinarith only [E, sq_pos_of_ne_zero him]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hu.le (by linarith))
      (mul_neg_of_pos_of_neg hh (by linarith))
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hu (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos hh.le (by linarith))

/-- The nonzero closed right strip excludes only the genuine log
singularity at (w=0). In particular all four logs are continuous
when (a=0) at either endpoint, and also on the open vertical edge
above and below zero. -/
theorem closedRightStripPhase_branches {a b u h : ℝ} {w : ℂ}
    (ha0 : 0≤a) (hu : 0<u) (hh : 0<h)
    (ha : a=u-h) (hb2 : b^2=4*u*h) (hw : w≠0)
    (hx : a≤w.re) (hy : w.im∈Icc (-b) b) :
    let T := closedStripRoot a b w
    let p := rootSheet a u w T
    let q := rootSheet a u w (-T)
    p∈Complex.slitPlane ∧ -q∈Complex.slitPlane ∧
      1-p∈Complex.slitPlane ∧ 1-q∈Complex.slitPlane ∧ p.re<1 ∧ q.re<1 := by
  intro T p q
  obtain ⟨hs,hpQ,_⟩ := sheet_products_of_root hu ha hb2 (closedStripRoot_sq a b w)
  have hpq : p*q≠0 := by
    intro H
    change (u:ℂ)*(p*q)=-(h:ℂ) at hpQ
    rw [H,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at hpQ
    exact (Complex.ofReal_ne_zero.mpr hh.ne') hpQ
  have hp0 : p≠0 := left_ne_zero_of_mul hpq
  have hq0 : q≠0 := right_ne_zero_of_mul hpq
  have hq : q.re≤0 := by
    have hT := closedStripRoot_re_nonneg (a:=a) hy
    unfold q rootSheet
    rw [show (2*(u:ℂ)) = ((2*u:ℝ):ℂ) by push_cast; ring,Complex.div_ofReal_re]
    simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.neg_re]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hx,hT]) (by positivity)
  have Hp : p = -((h/u:ℝ):ℂ)*q⁻¹ := by
    have hu0 : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    push_cast
    field_simp [hu0,hq0]
    linear_combination hpQ
  have hp : 0≤p.re := by
    rw [Hp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero,Complex.inv_re]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_nonneg hh.le hu.le))
      (div_nonpos_of_nonpos_of_nonneg hq (Complex.normSq_nonneg _))
  have hrel := (sheet_relation_of_products hp0 hq0 (phaseDenom_product hs hpQ)).1
  have hp1 : p.re<1 := by
    apply lt_of_not_ge
    intro H
    have hpne : p≠1 := by
      intro E
      rw [E] at hrel
      exact hw (by simpa [sheetMap] using hrel)
    have hn := re_sheetMap_of_one_le_strict hu hh H hpne
    rw [← hrel] at hn
    linarith only [hn,ha0,hx]
  have slit_of_re_nonneg {z : ℂ} (h : 0≤z.re) (hz : z≠0) : z∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases h.eq_or_lt with E|H
    · right
      intro hi
      exact hz (Complex.ext (by simpa using E.symm) (by simpa using hi))
    · exact Or.inl H
  exact ⟨slit_of_re_nonneg hp hp0,
    slit_of_re_nonneg (by simpa only [Complex.neg_re] using neg_nonneg.mpr hq) (neg_ne_zero.mpr hq0),
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith)),
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith)),hp1,hq.trans_lt (by norm_num)⟩

private theorem orientedG_continuousAt {ι : Type*} [TopologicalSpace ι] {i : ι}
    {u h R lam ε : ι→ℝ} {w p : ι→ℂ} (s : ℂ)
    (hu : ContinuousAt u i) (hh : ContinuousAt h i) (hR : ContinuousAt R i)
    (hR0 : R i≠0) (hh0 : h i≠0) (hlam : ContinuousAt lam i) (he : ContinuousAt ε i)
    (hw : ContinuousAt w i) (hp : ContinuousAt p i)
    (hs : s * p i∈Complex.slitPlane) (hs₁ : 1-p i∈Complex.slitPlane) :
    ContinuousAt (fun j => orientedG (u j) (h j) (R j) (lam j) (ε j) s (w j) (p j)) i := by
  have H := (continuousAt_clog hs).comp (f:=fun j => s*p j)
    (continuousAt_const.mul hp)
  have H₁ := (continuousAt_clog hs₁).comp (f:=fun j => 1-p j)
    (continuousAt_const.sub hp)
  have Hh := (Real.continuousAt_log hh0).comp hh
  have HR : ContinuousAt (fun j => 2/R j) i := continuousAt_const.div hR hR0
  unfold orientedG
  fun_prop

/-- Joint parameter-and-position continuity of the completed right-sheet
phase away from its genuine origin singularity. Taking the parameters
to be the coordinate projections gives precisely the compactness input. -/
theorem continuousAt_closedRightStripPhase {ι : Type*} [TopologicalSpace ι] {i : ι}
    {a b u h R lam ε : ι→ℝ} {w : ι→ℂ}
    (haC : ContinuousAt a i) (hbC : ContinuousAt b i) (huC : ContinuousAt u i)
    (hhC : ContinuousAt h i) (hRC : ContinuousAt R i) (hlamC : ContinuousAt lam i)
    (heC : ContinuousAt ε i) (hwC : ContinuousAt w i)
    (ha0 : 0≤a i) (hu : 0<u i) (hh : 0<h i) (hR0 : 0<R i)
    (ha : a i=u i-h i) (hb2 : (b i)^2=4*u i*h i) (hw : w i≠0)
    (hx : a i≤(w i).re) (hy : (w i).im∈Icc (-b i) (b i)) :
    ContinuousAt (fun j => closedRightStripPhase (a j) (b j) (u j) (h j)
      (R j) (lam j) (ε j) (w j)) i := by
  let T j := closedStripRoot (a j) (b j) (w j)
  let p j := rootSheet (a j) (u j) (w j) (T j)
  let q j := rootSheet (a j) (u j) (w j) (-T j)
  have hT : ContinuousAt T i := continuousAt_closedStripRoot haC hbC hwC hy
  have hden : 2*(u i:ℂ)≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hu.ne')
  have hp : ContinuousAt p i := by
    unfold p rootSheet
    exact ((Complex.continuous_ofReal.continuousAt.comp haC).sub hwC |>.add hT).div
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp huC)) hden
  have hq : ContinuousAt q i := by
    unfold q rootSheet
    exact ((Complex.continuous_ofReal.continuousAt.comp haC).sub hwC |>.add hT.neg).div
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp huC)) hden
  obtain ⟨hPs,hQs,hP₁,hQ₁,_,_⟩ := closedRightStripPhase_branches ha0 hu hh ha hb2 hw hx hy
  exact (orientedG_continuousAt 1 huC hhC hRC hR0.ne' hh.ne' hlamC heC hwC hp
    (by simpa only [one_mul] using hPs) hP₁).sub
    (orientedG_continuousAt (-1) huC hhC hRC hR0.ne' hh.ne' hlamC heC hwC hq
      (by simpa only [neg_mul,one_mul] using hQs) hQ₁)


/-- Away from the tips and the genuine origin singularity, the physical
phase is differentiable at every point of the *closed* right strip.
This supplies both the left vertical boundary derivative and the
horizontal estimate at endpoint height. -/
theorem closedRightStripPhase_hasDerivAt {a b u h R lam ε : ℝ} {w : ℂ}
    (ha0 : 0≤a) (hu : 0<u) (hh : 0<h) (hR : 0<R)
    (ha : a=u-h) (hb2 : b^2=4*u*h) (hRsum : R=u+h) (hlam : lam=h*(2/R+ε))
    (hw : w≠0) (hD : radicand a b w≠0) (hx : a≤w.re) (hy : w.im∈Icc (-b) b) :
    HasDerivAt (closedRightStripPhase a b u h R lam ε)
      (closedStripRoot a b w * phaseM u h R ε w) w := by
  let T := closedStripRoot a b
  let p (z : ℂ) := rootSheet a u z (T z)
  let q (z : ℂ) := rootSheet a u z (-T z)
  obtain ⟨hp0,hq0,hpS₁,hqS₁,hp1,hq1⟩ := closedRightStripPhase_branches ha0 hu hh ha hb2 hw hx hy
  obtain ⟨hs,hpQ,hT⟩ := sheet_products_of_root hu ha hb2 (closedStripRoot_sq a b w)
  have hDre : 0≤(radicand a b w).re := by
    unfold radicand
    simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,mul_zero,sub_zero]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (show 0≤b+w.im by linarith [hy.1]),
      sq_nonneg (w.re-a)]
  have hDs : radicand a b w∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases hDre.eq_or_lt with E|H
    · right
      intro hi
      exact hD (Complex.ext (by simpa using E.symm) (by simpa using hi))
    · exact Or.inl H
  have hd : DifferentiableAt ℂ (radicand a b) w := by unfold radicand; fun_prop
  have hc := hd.clog hDs
  have ht0 : DifferentiableAt ℂ (stripRoot a b) w := by unfold stripRoot; exact (hc.div_const _).cexp
  have hDEv : ∀ᶠ z : ℂ in 𝓝 w, radicand a b z≠0 :=
    hd.continuousAt.eventually_ne hD
  have ht : DifferentiableAt ℂ T w :=
    ht0.congr_of_eventuallyEq (hDEv.mono fun z hz => closedStripRoot_eq hz)
  have hlin : DifferentiableAt ℂ (fun z : ℂ => (a:ℂ)-z) w := by fun_prop
  have hdp : DifferentiableAt ℂ p w := (hlin.add ht).div_const _
  have hdq : DifferentiableAt ℂ q w := (hlin.add ht.neg).div_const _
  have hpEv : ∀ᶠ z in 𝓝 w, p z≠0 := hdp.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hp0)
  have hqEv : ∀ᶠ z in 𝓝 w, q z≠0 := hdq.continuousAt.eventually_ne
    (neg_ne_zero.mp (Complex.slitPlane_ne_zero hq0))
  have Hrel : ∀ᶠ z : ℂ in 𝓝 w, z=sheetMap u h (p z) ∧ z=sheetMap u h (q z) := by
    filter_upwards [hpEv,hqEv] with z hp' hq'
    obtain ⟨hs',hprod,_⟩ := sheet_products_of_root hu ha hb2 (closedStripRoot_sq a b z)
    exact sheet_relation_of_products hp' hq' (phaseDenom_product hs' hprod)
  have hpS : (1:ℂ)*p w∈Complex.slitPlane := by simpa only [one_mul] using hp0
  have hqS : (-1:ℂ)*q w∈Complex.slitPlane := by simpa only [neg_mul,one_mul] using hq0
  have HP := orientedG_hasDerivAt_of_sheet hR hRsum hlam (hasDerivAt_id w)
    hdp.hasDerivAt one_ne_zero hpS hpS₁ (Hrel.mono fun _ H => H.1)
  have HQ := orientedG_hasDerivAt_of_sheet hR hRsum hlam (hasDerivAt_id w)
    hdq.hasDerivAt (neg_ne_zero.mpr one_ne_zero) hqS hqS₁ (Hrel.mono fun _ H => H.2)
  obtain ⟨hrat,hlog⟩ := sheet_log_difference_lt_one hu hp1 hq1 hs hpQ hT
  have H := HP.sub HQ
  simp only [one_mul] at H
  change HasDerivAt _ (sheetRate R ε (p w)-sheetRate R ε (q w)) w at H
  rw [sheetRate_difference hrat hlog] at H
  exact H

/-- On the open right strip this is the true signed `T*M` for the
uncompleted phase, through the real axis. -/
theorem rightStripPhase_hasDerivAt {a b u h R lam ε : ℝ} {w : ℂ}
    (ha0 : 0≤a) (hu : 0<u) (hh : 0<h) (hR : 0<R)
    (ha : a=u-h) (hb2 : b^2=4*u*h) (hRsum : R=u+h) (hlam : lam=h*(2/R+ε))
    (hx : a<w.re) (hy : w.im∈Ioo (-b) b) :
    HasDerivAt (rightStripPhase a b u h R lam ε)
      (stripRoot a b w * phaseM u h R ε w) w := by
  have h0 : w≠0 := by
    intro E
    rw [E,Complex.zero_re] at hx
    linarith [hx,ha0]
  have hD : radicand a b w≠0 := Complex.slitPlane_ne_zero
    (Complex.mem_slitPlane_iff.mpr (Or.inl (radicand_re_pos (a:=a) hy)))
  have H := closedRightStripPhase_hasDerivAt ha0 hu hh hR ha hb2 hRsum hlam h0 hD hx.le
    ⟨hy.1.le,hy.2.le⟩
  rw [closedStripRoot_eq hD] at H
  have hlocal : ∀ᶠ z : ℂ in 𝓝 w, z.im∈Ioo (-b) b :=
    (isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hy
  exact H.congr_of_eventuallyEq (hlocal.mono fun z hz => (closedRightStripPhase_eq hz).symm)


end
end Nuttall.DeficitI.RightStripPhase

#print axioms Nuttall.DeficitI.RightStripPhase.rightStripPhase_hasDerivAt

#print axioms Nuttall.DeficitI.RightStripPhase.continuousAt_closedStripRoot
#print axioms Nuttall.DeficitI.RightStripPhase.closedRightStripPhase_re_eq_zero_of_tip

#print axioms Nuttall.DeficitI.RightStripPhase.closedRightStripPhase_branches
#print axioms Nuttall.DeficitI.RightStripPhase.continuousAt_closedRightStripPhase

#print axioms Nuttall.DeficitI.RightStripPhase.closedRightStripPhase_hasDerivAt
