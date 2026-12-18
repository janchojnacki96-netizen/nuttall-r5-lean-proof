import Nuttall.DeficitIRightStripPhase
import Nuttall.DeficitIEndpointChartUniformInput
import Mathlib.Data.Fin.VecNotation

/-! The sign and quantitative growth of the actual completed D5 phase
on the boundary of the right-hand strip. -/
namespace Nuttall.DeficitI.RightStripBoundary

open Complex Set MeasureTheory
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointNegativeRay
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.RightStripPhase
open scoped Interval Topology

noncomputable section

/-- Only the physical identities and basic signs for the D5 geometry.
The compact parameter bounds can be supplied separately. -/
structure PhaseData (a b u h R lam ε : ℝ) : Prop where
  a_nonneg : 0≤a
  b_pos : 0<b
  u_pos : 0<u
  h_pos : 0<h
  R_pos : 0<R
  eps_nonneg : 0≤ε
  a_eq : a=u-h
  b_sq : b^2=4*u*h
  R_eq : R=u+h
  lam_eq : lam=h*(2/R+ε)

def boundaryRePhase (a b u h R lam ε x y : ℝ) : ℝ :=
  (closedRightStripPhase a b u h R lam ε (cartPoint x y)).re

private theorem radicand_cart_re (a b x y : ℝ) :
    (radicand a b (cartPoint x y)).re=(x-a)^2+(b-y)*(b+y) := by
  simp only [radicand,pow_two,Complex.add_re,Complex.mul_re,Complex.sub_re,
    Complex.sub_im,cartPoint_re,cartPoint_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,mul_zero]
  ring

private theorem radicand_cart_im (a b x y : ℝ) :
    (radicand a b (cartPoint x y)).im=2*(x-a)*y := by
  simp only [radicand,pow_two,Complex.add_im,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,cartPoint_re,cartPoint_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,mul_zero,
    add_zero,zero_mul]
  ring

private theorem radicand_cart_ne_zero {a b x y : ℝ} (hb : 0<b)
    (hy : y∈Icc (-b) b) (hs : a<x ∨ y∈Ioo (-b) b) :
    radicand a b (cartPoint x y)≠0 := by
  have H : 0<(radicand a b (cartPoint x y)).re := by
    rw [radicand_cart_re]
    rcases hs with hx|hy'
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hx))
        (mul_nonneg (sub_nonneg.mpr hy.2) (by linarith [hy.1]))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sub_pos.mpr hy'.2) (by linarith [hy'.1]))
  intro h
  rw [h,Complex.zero_re] at H
  exact lt_irrefl _ H

private theorem cart_ne_zero {x y : ℝ} (h : x≠0 ∨ y≠0) : cartPoint x y≠0 := by
  intro E
  have Hx := congrArg Complex.re E
  have Hy := congrArg Complex.im E
  simp only [cartPoint_re,Complex.zero_re] at Hx
  simp only [cartPoint_im,Complex.zero_im] at Hy
  exact h.elim (fun h => h Hx) (fun h => h Hy)

private theorem phase_cart_continuousAt {a b u h R lam ε x y : ℝ}
    (d : PhaseData a b u h R lam ε) (hx : a≤x) (hy : y∈Icc (-b) b)
    (h0 : cartPoint x y≠0) :
    ContinuousAt (closedRightStripPhase a b u h R lam ε) (cartPoint x y) := by
  exact continuousAt_closedRightStripPhase
    (a:=fun _ => a) (b:=fun _ => b) (u:=fun _ => u) (h:=fun _ => h)
    (R:=fun _ => R) (lam:=fun _ => lam) (ε:=fun _ => ε) (w:=id)
    continuousAt_const continuousAt_const continuousAt_const continuousAt_const continuousAt_const
    continuousAt_const continuousAt_const continuousAt_id
    d.a_nonneg d.u_pos d.h_pos d.R_pos d.a_eq d.b_sq h0
    (by simpa using hx) (by simpa using hy)

/-- Off-height branch points both real coordinate derivatives are the
corresponding components of the same analytic derivative. -/
theorem boundaryRePhase_hasDerivAt_horizontal {a b u h R lam ε x y : ℝ}
    (d : PhaseData a b u h R lam ε) (hx : a<x) (hy : y∈Icc (-b) b) :
    HasDerivAt (fun z => boundaryRePhase a b u h R lam ε z y)
      (closedStripRoot a b (cartPoint x y)*phaseM u h R ε (cartPoint x y)).re x := by
  have H := closedRightStripPhase_hasDerivAt d.a_nonneg d.u_pos d.h_pos d.R_pos d.a_eq d.b_sq
    d.R_eq d.lam_eq (cart_ne_zero (Or.inl (d.a_nonneg.trans_lt hx).ne'))
    (radicand_cart_ne_zero d.b_pos hy (Or.inl hx)) (by simpa using hx.le) (by simpa using hy)
  have HD := H.comp x (horizontal_hasDerivAt y x)
  simpa only [boundaryRePhase, Function.comp_def, mul_one, Complex.reCLM_apply] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x HD

private theorem boundaryRePhase_hasDerivAt_vertical {a b u h R lam ε y : ℝ}
    (d : PhaseData a b u h R lam ε) (hy : y∈Ioo (-b) b)
    (h0 : cartPoint a y≠0) :
    HasDerivAt (boundaryRePhase a b u h R lam ε a)
      (-(closedStripRoot a b (cartPoint a y)*phaseM u h R ε (cartPoint a y)).im) y := by
  have hy' := Ioo_subset_Icc_self (a:=-b) (b:=b) hy
  have H := closedRightStripPhase_hasDerivAt d.a_nonneg d.u_pos d.h_pos d.R_pos d.a_eq d.b_sq
    d.R_eq d.lam_eq h0 (radicand_cart_ne_zero d.b_pos hy' (Or.inr hy)) (by simp) (by simpa using hy')
  have HD := H.comp y (vertical_hasDerivAt a y)
  change HasDerivAt (fun t : ℝ => (closedRightStripPhase a b u h R lam ε (cartPoint a t)).re) _ y
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.mul_I_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt y HD

theorem boundaryRePhase_tip {a b u h R lam ε : ℝ} (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
    boundaryRePhase a b u h R lam ε a (σ*b)=0 := by
  apply closedRightStripPhase_re_eq_zero_of_tip
  apply Complex.ext
  · rw [radicand_cart_re,Complex.zero_re]
    rcases hσ with rfl|rfl <;> ring
  · rw [radicand_cart_im,Complex.zero_im]; ring

/-- Exact opposite-height equality of the real part. We use only the
existing conjugation of the real part, not a phase period claim. -/
theorem boundaryRePhase_height_reflection {a b u h R lam ε x y : ℝ}
    (d : PhaseData a b u h R lam ε) (hy : y∈Ioo 0 b) :
    boundaryRePhase a b u h R lam ε x (-y)=boundaryRePhase a b u h R lam ε x y := by
  have H : (cartPoint x y).im∈Ioo (-b) b := by
    rw [cartPoint_im]
    exact ⟨by linarith only [hy.1,d.b_pos],hy.2⟩
  have H' : (cartPoint x (-y)).im∈Ioo (-b) b := by
    rw [cartPoint_im]
    exact ⟨by linarith only [hy.2],by linarith only [hy.1,d.b_pos]⟩
  unfold boundaryRePhase
  rw [closedRightStripPhase_eq H',closedRightStripPhase_eq H,rightStripPhase_re_eq_local,
    rightStripPhase_re_eq_local]
  exact phase_height_reflection d.u_pos d.b_pos hy

/-- Positive vertical derivative on the open upper left edge. -/
theorem left_boundary_deriv_pos {a b u h R lam ε y : ℝ}
    (d : PhaseData a b u h R lam ε) (hy : y∈Ioo 0 b) :
    0<deriv (boundaryRePhase a b u h R lam ε a) y := by
  let w := cartPoint a y
  let T := closedStripRoot a b w
  let M := phaseM u h R ε w
  have hY : y∈Ioo (-b) b := ⟨by linarith only [hy.1,d.b_pos],hy.2⟩
  have hY' : w.im∈Ioo (-b) b := by simpa [w] using hY
  have hT : 0<T.re := by
    unfold T
    rw [closedStripRoot_eq_stripRoot hY']
    exact (stripRoot_data hY').2
  have hT₀ : T.im=0 := by
    have H := congrArg Complex.im (closedStripRoot_sq a b w)
    change (T^2).im=(radicand a b (cartPoint a y)).im at H
    rw [radicand_cart_im,sub_self,mul_zero,zero_mul,pow_two,Complex.mul_im] at H
    have H' : T.re*T.im=0 := by nlinarith only [H]
    exact (mul_eq_zero.mp H').resolve_left hT.ne'
  have hM : M.im<0 := phaseM_upper_im_neg d.u_pos d.h_pos.le d.R_pos d.eps_nonneg
    (by simpa [w] using d.a_nonneg) (by simpa [w] using hy.1)
  rw [(boundaryRePhase_hasDerivAt_vertical d hY (cart_ne_zero (Or.inr hy.1.ne'))).deriv]
  change 0 < -(T*M).im
  rw [Complex.mul_im,hT₀,zero_mul,add_zero]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg hT hM)

/-- All regular points on the left edge below either tip have negative
real phase. The missing origin when a=0 is not assigned a phase value. -/
theorem left_boundary_neg {a b u h R lam ε y : ℝ}
    (d : PhaseData a b u h R lam ε) (hy : y∈Ioo (-b) b)
    (h0 : cartPoint a y≠0) : boundaryRePhase a b u h R lam ε a y<0 := by
  have upper {v : ℝ} (hv : 0≤v) (hb : v<b) (h0v : cartPoint a v≠0) :
      boundaryRePhase a b u h R lam ε a v<0 := by
    have hc : ContinuousOn (boundaryRePhase a b u h R lam ε a) (Icc v b) := by
      intro t ht
      have ht' : t∈Icc (-b) b := ⟨by linarith only [ht.1,hv,d.b_pos],ht.2⟩
      have h0t : cartPoint a t≠0 := by
        by_cases h : t=0
        · have hv₀ : v=0 := by linarith only [h,ht.1,hv]
          simpa only [h,hv₀] using h0v
        · exact cart_ne_zero (Or.inr h)
      have H := (phase_cart_continuousAt d le_rfl ht' h0t).comp
        ((vertical_hasDerivAt a t).continuousAt)
      exact (Complex.continuous_re.continuousAt.comp H).continuousWithinAt
    have hm : StrictMonoOn (boundaryRePhase a b u h R lam ε a) (Icc v b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) hc
      intro t ht
      rw [interior_Icc] at ht
      exact left_boundary_deriv_pos d ⟨hv.trans_lt ht.1,ht.2⟩
    have H := hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
    simpa using H.trans_le (by simpa using (boundaryRePhase_tip
      (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) 1 (Or.inl rfl)).le)
  rcases le_or_gt 0 y with hy₀|hy₀
  · exact upper hy₀ hy.2 h0
  · have H : -y∈Ioo 0 b := ⟨by linarith,by linarith only [hy.1]⟩
    have H' := boundaryRePhase_height_reflection (x:=a) d H
    rw [neg_neg] at H'
    exact H'.trans_lt (upper H.1.le H.2 (cart_ne_zero (Or.inr H.1.ne')))

/-- Real part of the integral multiplier is nonnegative without losing
the explicit rational lower bound. -/
theorem phaseM_re_rational_lower {u h R ε : ℝ} {w : ℂ}
    (hu : 0<u) (hh : 0≤h) (hR : 0<R) (he : 0≤ε) (hw : 0<w.re) :
    (2/R)*(w.re/Complex.normSq w)≤(phaseM u h R ε w).re := by
  let D := phaseDenom u h w
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<(D t).re := by
    change 0<(phaseDenom u h w t).re
    simp only [phaseDenom,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rcases ht.1.eq_or_lt with E|H
    · simp [← E,hu]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg hu.le (mul_nonneg hh ht.1)))
        (mul_pos H hw)
  have hc : ContinuousOn D (Icc (0:ℝ) 1) := by unfold D phaseDenom; fun_prop
  have hi : IntervalIntegrable (fun t => (D t)⁻¹) volume 0 1 :=
    (hc.inv₀ (fun t ht E => by have H := hD t ht; rw [E,Complex.zero_re] at H; linarith)).intervalIntegrable_of_Icc
      (by norm_num)
  let J := ∫ t in (0:ℝ)..1, (D t)⁻¹
  have HJ : J.re = ∫ t in (0:ℝ)..1, ((D t)⁻¹).re := by
    symm
    simpa only [J,Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hi
  have hJ : 0≤J.re := by
    rw [HJ]
    apply intervalIntegral.integral_nonneg (by norm_num)
    exact fun t ht => by rw [Complex.inv_re]; exact div_nonneg (hD t ht).le (Complex.normSq_nonneg _)
  change _ ≤ (((2/R:ℝ):ℂ)*w⁻¹+(ε:ℂ)*J).re
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.inv_re]
  exact le_add_of_nonneg_right (mul_nonneg he hJ)

/-- Horizontal positivity on the whole closed height range, without
taking a limit from the open strip at `y=±b`. -/
theorem horizontal_multiplier_bounds {a b u h R ε x y : ℝ}
    (ha : 0≤a) (hb : 0<b) (hu : 0<u) (hh : 0≤h) (hR : 0<R) (he : 0≤ε)
    (hx : a<x) (hy : y∈Icc (-b) b) :
    let w := cartPoint x y
    let T := closedStripRoot a b w
    let M := phaseM u h R ε w
    x-a≤T.re ∧ T.re*M.re≤(T*M).re := by
  intro w T M
  have hD := radicand_cart_ne_zero hb hy (Or.inl hx)
  have hTnn : 0≤T.re := by
    unfold T
    rw [closedStripRoot_eq hD,stripRoot,Complex.exp_re,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_im,Complex.log_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith only [Complex.neg_pi_lt_arg (radicand a b w)],
        by linarith only [Complex.arg_le_pi (radicand a b w)]⟩)
  have ht := closedStripRoot_sq a b w
  have htre := congrArg Complex.re ht
  have htim := congrArg Complex.im ht
  change (T^2).re=(radicand a b (cartPoint x y)).re at htre
  change (T^2).im=(radicand a b (cartPoint x y)).im at htim
  rw [radicand_cart_re,pow_two,Complex.mul_re] at htre
  rw [radicand_cart_im,pow_two,Complex.mul_im] at htim
  have hre : x-a≤T.re := by
    by_contra! h
    have H := mul_pos (sub_pos.mpr h) (show 0<x-a+T.re by linarith only [hx,hTnn])
    have Hy := mul_nonneg (sub_nonneg.mpr hy.2) (show 0≤b+y by linarith only [hy.1])
    nlinarith only [H,htre,Hy,sq_nonneg T.im]
  have hSign := (phaseM_signs hu hh hR he (w:=w) (by simpa [w] using ha.trans_lt hx)).2
  change w.im*M.im≤0 at hSign
  have hTI : T.re*T.im=(x-a)*y := by nlinarith only [htim]
  have hTm : T.im*M.im≤0 := by
    have H : T.re*(T.im*M.im)=(x-a)*(w.im*M.im) := by
      calc
        _ = (T.re*T.im)*M.im := by ring
        _ = _ := by rw [hTI]; simp [w]; ring
    by_contra! h
    have hp := mul_pos ((sub_pos.mpr hx).trans_le hre) h
    rw [H] at hp
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.le) hSign)) hp
  exact ⟨hre,by rw [Complex.mul_re]; linarith only [hTm]⟩

theorem right_horizontal_deriv_pos {a b u h R lam ε x y : ℝ}
    (d : PhaseData a b u h R lam ε) (hx : a<x) (hy : y∈Icc (-b) b) :
    0<deriv (fun z => boundaryRePhase a b u h R lam ε z y) x := by
  let w := cartPoint x y
  let T := closedStripRoot a b w
  let M := phaseM u h R ε w
  obtain ⟨hTL,hD⟩ := horizontal_multiplier_bounds d.a_nonneg d.b_pos d.u_pos d.h_pos.le
    d.R_pos d.eps_nonneg hx hy
  have hM : 0<M.re := (phaseM_signs d.u_pos d.h_pos.le d.R_pos d.eps_nonneg
    (by simpa [w] using d.a_nonneg.trans_lt hx)).1
  rw [(boundaryRePhase_hasDerivAt_horizontal d hx hy).deriv]
  exact (mul_pos ((sub_pos.mpr hx).trans_le hTL) hM).trans_le hD

/-- Beyond x≥2a and x≥b, the true horizontal derivative is at least
1/(2Rmax). The claim includes endpoint heights y=±b. -/
theorem right_horizontal_deriv_lower {a b u h R lam ε Rmax x y : ℝ}
    (d : PhaseData a b u h R lam ε) (hRmax : R≤Rmax) (hxa : 2*a≤x) (hxb : b≤x)
    (hy : y∈Icc (-b) b) :
    1/(2*Rmax)≤deriv (fun z => boundaryRePhase a b u h R lam ε z y) x := by
  have hx0 := d.b_pos.trans_le hxb
  have hx : a<x := by linarith only [hxa,hx0]
  have hRmax' := d.R_pos.trans_le hRmax
  let w := cartPoint x y
  let T := closedStripRoot a b w
  let M := phaseM u h R ε w
  obtain ⟨hTL,hD⟩ := horizontal_multiplier_bounds d.a_nonneg d.b_pos d.u_pos d.h_pos.le
    d.R_pos d.eps_nonneg hx hy
  have hT : x/2≤T.re := by
    change x-a≤T.re at hTL
    linarith only [hxa,hTL]
  have hM := phaseM_re_rational_lower d.u_pos d.h_pos.le d.R_pos d.eps_nonneg
    (w:=w) (by simpa [w] using hx0)
  have hn : Complex.normSq w≤2*x^2 := by
    have hy' : |y|≤x := (abs_le.mpr hy).trans hxb
    have H := pow_le_pow_left₀ (abs_nonneg y) hy' 2
    have H' : y*y≤x*x := by simpa only [pow_two,abs_mul_abs_self] using H
    simp only [w,Complex.normSq_apply,cartPoint_re,cartPoint_im,pow_two]
    nlinarith only [H']
  have hn0 : 0<Complex.normSq w := Complex.normSq_pos.mpr (cart_ne_zero (Or.inl hx0.ne'))
  have hML : 1/(R*x)≤M.re := calc
    _ = (2/R)*(x/(2*x^2)) := by field_simp [hx0.ne',d.R_pos.ne']
    _ ≤ (2/R)*(x/Complex.normSq w) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hx0.le hn0 hn) (by positivity [d.R_pos])
    _ ≤ M.re := by simpa [w,M] using hM
  have hXL : 1/(2*R)≤T.re*M.re := by
    calc
      _ = (x/2)*(1/(R*x)) := by field_simp [hx0.ne',d.R_pos.ne']
      _ ≤ _ := mul_le_mul hT hML (by positivity [d.R_pos]) (hT.trans' (by positivity [hx0]))
  rw [(boundaryRePhase_hasDerivAt_horizontal d hx hy).deriv]
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity [d.R_pos])
    (by linarith only [hRmax])).trans (hXL.trans hD)


/-- Two arbitrary positive right abscissae after the large-x threshold,
with one fixed height in the closed interval. -/
theorem right_horizontal_increment_lower {a b u h R lam ε Rmax x X y : ℝ}
    (d : PhaseData a b u h R lam ε) (hRmax : R≤Rmax) (hxa : 2*a≤x) (hxb : b≤x)
    (hy : y∈Icc (-b) b) (hX : x≤X) :
    (1/(2*Rmax))*(X-x)≤boundaryRePhase a b u h R lam ε X y-boundaryRePhase a b u h R lam ε x y := by
  let f (z : ℝ) := boundaryRePhase a b u h R lam ε z y
  have HX (z : ℝ) (hz : z∈Icc x X) : a<z := by
    have H := d.b_pos.trans_le hxb
    linarith only [H,hxa,hz.1]
  have HD (z : ℝ) (hz : z∈Icc x X) :
      HasDerivAt f (closedStripRoot a b (cartPoint z y)*phaseM u h R ε (cartPoint z y)).re z :=
    boundaryRePhase_hasDerivAt_horizontal d (HX z hz) hy
  have HC : ContinuousOn f (Icc x X) := fun z hz => (HD z hz).continuousAt.continuousWithinAt
  have Hder : DifferentiableOn ℝ f (interior (Icc x X)) :=
    fun z hz => (HD z (interior_subset hz)).differentiableAt.differentiableWithinAt
  exact (convex_Icc x X).mul_sub_le_image_sub_of_le_deriv HC Hder
    (fun z hz => right_horizontal_deriv_lower d hRmax
      (hxa.trans (interior_subset hz).1) (hxb.trans (interior_subset hz).1) hy)
    x (left_mem_Icc.mpr hX) X (right_mem_Icc.mpr hX) hX

/-- On a compact parameter family the fixed right anchor has a single
lower bound, including the extreme heights, by genuine joint continuity.
The parameter space may be a closed box cut out by the saddle equations;
no continuity of a selected zero is assumed here. -/
theorem compact_anchor_lower {ι : Type*} [TopologicalSpace ι] {P : Set ι}
    {a b u h R lam ε : ι→ℝ} {x₀ : ℝ}
    (hP : IsCompact P) (ha : Continuous a) (hb : Continuous b) (hu : Continuous u)
    (hh : Continuous h) (hR : Continuous R) (hlam : Continuous lam) (he : Continuous ε)
    (hdata : ∀ i∈P, PhaseData (a i) (b i) (u i) (h i) (R i) (lam i) (ε i))
    (hxa : ∀ i∈P, a i≤x₀) (h₀ : 0<x₀) :
    ∃ B : ℝ, ∀ i∈P, ∀ y∈Icc (-b i) (b i),
      B≤boundaryRePhase (a i) (b i) (u i) (h i) (R i) (lam i) (ε i) x₀ y := by
  let S := P ×ˢ Icc (-1:ℝ) 1
  let w (j : ι×ℝ) := cartPoint x₀ (b j.1*j.2)
  let F (j : ι×ℝ) := (closedRightStripPhase (a j.1) (b j.1) (u j.1) (h j.1)
     (R j.1) (lam j.1) (ε j.1) (w j)).re
  have hS : IsCompact S := hP.prod isCompact_Icc
  have hY (i : ι) (hi : i∈P) (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) :
      b i*z∈Icc (-b i) (b i) := by
    constructor
    · simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left hz.1 (hdata i hi).b_pos.le
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2 (hdata i hi).b_pos.le
  have hF : ContinuousOn F S := by
    intro j hj
    have d := hdata j.1 hj.1
    have hw : Continuous w := by unfold w cartPoint; fun_prop
    have hc := continuousAt_closedRightStripPhase
      ((ha.comp continuous_fst).continuousAt (x:=j))
      ((hb.comp continuous_fst).continuousAt (x:=j))
      ((hu.comp continuous_fst).continuousAt (x:=j))
      ((hh.comp continuous_fst).continuousAt (x:=j))
      ((hR.comp continuous_fst).continuousAt (x:=j))
      ((hlam.comp continuous_fst).continuousAt (x:=j))
      ((he.comp continuous_fst).continuousAt (x:=j))
      (hw.continuousAt (x:=j)) d.a_nonneg d.u_pos d.h_pos d.R_pos d.a_eq d.b_sq
      (cart_ne_zero (Or.inl h₀.ne')) (by simpa [w] using hxa j.1 hj.1)
      (by simpa [w] using hY j.1 hj.1 j.2 hj.2)
    exact (Complex.continuous_re.continuousAt.comp hc).continuousWithinAt
  by_cases hn : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := hS.exists_isMinOn hn hF
    refine ⟨F j,fun i hi y hy => ?_⟩
    have hb' := (hdata i hi).b_pos
    have Hz : y/b i∈Icc (-1:ℝ) 1 := by
      exact ⟨(le_div_iff₀ hb').mpr (by simpa only [neg_mul,one_mul] using hy.1),
        (div_le_iff₀ hb').mpr (by simpa only [one_mul] using hy.2)⟩
    have H := isMinOn_iff.mp hmin (i,y/b i) ⟨hi,Hz⟩
    have E : b i*(y/b i)=y := by field_simp [hb'.ne']
    simpa [F,w,E,boundaryRePhase] using H
  · refine ⟨0,fun i hi _ _ => ?_⟩
    exact (hn ⟨(i,0),hi,by norm_num⟩).elim

/-- Compact-anchor and quantitative-growth assembly: one right
boundary has uniformly positive real phase at every admissible height. -/
theorem exists_uniform_right_boundary {ι : Type*} [TopologicalSpace ι] {P : Set ι}
    {a b u h R lam ε : ι→ℝ} {x₀ Rmax : ℝ}
    (hP : IsCompact P) (ha : Continuous a) (hb : Continuous b) (hu : Continuous u)
    (hh : Continuous h) (hR : Continuous R) (hlam : Continuous lam) (he : Continuous ε)
    (hdata : ∀ i∈P, PhaseData (a i) (b i) (u i) (h i) (R i) (lam i) (ε i))
    (hxa : ∀ i∈P, 2*a i≤x₀) (hxb : ∀ i∈P, b i≤x₀)
    (h₀ : 0<x₀) (hRmax : 0<Rmax) (hRle : ∀ i∈P, R i≤Rmax) :
    ∃ X : ℝ, x₀<X ∧
      ∀ i∈P, ∀ y∈Icc (-b i) (b i),
        0<boundaryRePhase (a i) (b i) (u i) (h i) (R i) (lam i) (ε i) X y := by
  obtain ⟨B,hB⟩ := compact_anchor_lower hP ha hb hu hh hR hlam he hdata
    (fun i hi => by linarith only [(hdata i hi).a_nonneg,hxa i hi]) h₀
  let X := x₀+2*Rmax*(1+|B|)
  have hp : 0<2*Rmax*(1+|B|) := by positivity
  have hX : x₀<X := by unfold X; linarith
  refine ⟨X,hX,fun i hi y hy => ?_⟩
  have H := right_horizontal_increment_lower (hdata i hi) (hRle i hi) (hxa i hi) (hxb i hi) hy hX.le
  have E : (1/(2*Rmax))*(X-x₀)=1+|B| := by
    unfold X
    field_simp [hRmax.ne']
    <;> ring
  rw [E] at H
  linarith only [H,hB i hi y hy,neg_abs_le B]


/-- Coordinates ordered as a,b,u,h,R,λ,ε; the compact family
contains every actual saddle and permits the two degenerate limits. -/
abbrev PhaseParameterVector := Fin 7 → ℝ

def parameterLower (C E : ℝ) : PhaseParameterVector :=
  ![0, endpointBMin C E, endpointUMin C, endpointHMin C E, endpointRMin C, 1/2, 0]

def parameterUpper (C E : ℝ) : PhaseParameterVector :=
  ![endpointRMax C, endpointRMax C, endpointRMax C, endpointRMax C, endpointRMax C, 4/3, E]

/-- Clipping log's argument below the in-box positive lower bound merely
gives a continuous extension of the *same* saddle equation. -/
def saddleParamDomain (C E : ℝ) : Set PhaseParameterVector :=
  Icc (parameterLower C E) (parameterUpper C E) ∩
    ({z | z 0 = z 2-z 3} ∩ ({z | (z 1)^2=4*z 2*z 3} ∩
    ({z | z 4=z 2+z 3} ∩ ({z | z 3*(2+z 6*z 4)=z 5*z 4} ∩
      {z | 2=z 4*(1+z 6*(Real.log (max (endpointUMin C) (z 2))+1-C))}))))

theorem isCompact_saddleParamDomain (C E : ℝ) : IsCompact (saddleParamDomain C E) := by
  have H (i : Fin 7) : Continuous (fun z : PhaseParameterVector => z i) := continuous_apply i
  have HL : Continuous (fun z : PhaseParameterVector => Real.log (max (endpointUMin C) (z 2))) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have Hpos : 0<max (endpointUMin C) (z 2) := (endpointUMin_pos C).trans_le (le_max_left ..)
    exact (Real.continuousAt_log Hpos.ne').comp
      (f:=fun i : PhaseParameterVector => max (endpointUMin C) (i 2)) ((continuous_const.max (H 2)).continuousAt (x:=z))
  unfold saddleParamDomain
  apply isCompact_Icc.inter_right
  refine (isClosed_eq (H 0) ((H 2).sub (H 3))).inter ?_
  refine (isClosed_eq ((H 1).pow 2) ((continuous_const.mul (H 2)).mul (H 3))).inter ?_
  refine (isClosed_eq (H 4) ((H 2).add (H 3))).inter ?_
  refine (isClosed_eq ((H 3).mul (continuous_const.add ((H 6).mul (H 4))))
    ((H 5).mul (H 4))).inter ?_
  exact isClosed_eq continuous_const ((H 4).mul (continuous_const.add ((H 6).mul
    ((HL.add_const 1).sub continuous_const))))

theorem saddleParamDomain_inputs {C E : ℝ} (hE : 0≤E) {z : PhaseParameterVector}
    (hz : z∈saddleParamDomain C E) :
    PhaseData (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) ∧
      z 0≤endpointRMax C ∧ z 1≤endpointRMax C ∧ z 4≤endpointRMax C := by
  have hl (i : Fin 7) := hz.1.1 i
  have hU (i : Fin 7) := hz.1.2 i
  have H₀ : 0≤z 0 := by simpa [parameterLower] using hl 0
  have H₁ : 0<z 1 := (endpointBMin_pos hE).trans_le (by simpa [parameterLower] using hl 1)
  have H₂ : 0<z 2 := (endpointUMin_pos C).trans_le (by simpa [parameterLower] using hl 2)
  have H₃ : 0<z 3 := (endpointHMin_pos hE).trans_le (by simpa [parameterLower] using hl 3)
  have H₄ : 0<z 4 := (endpointRMin_pos C).trans_le (by simpa [parameterLower] using hl 4)
  have H₆ : 0≤z 6 := by simpa [parameterLower] using hl 6
  have hLam : z 5=z 3*(2/z 4+z 6) := by
    have H := hz.2.2.2.2.1
    change z 3*(2+z 6*z 4)=z 5*z 4 at H
    field_simp [H₄.ne']
    linarith only [H]
  exact ⟨⟨H₀,H₁,H₂,H₃,H₄,H₆,hz.2.1,hz.2.2.1,hz.2.2.2.1,hLam⟩,
    by simpa [parameterUpper] using hU 0,by simpa [parameterUpper] using hU 1,
    by simpa [parameterUpper] using hU 4⟩

/-- Instantiation of the compact anchor for all physical saddles in the
manuscript, not just for a hypothesized compact family. -/
theorem exists_uniform_right_boundary_saddles (C E : ℝ) (hE : 0≤E) :
    ∃ X : ℝ, 2*endpointRMax C<X ∧
      ∀ {a b u h R lam ε : ℝ},
        0≤a → 0≤b → 0<u → 0<R → 0≤ε → ε≤E → (1/2:ℝ)≤lam → lam≤4/3 →
        h=lam*R/(2+ε*R) → u=R-h → a=u-h → b^2=4*u*h →
        2/R=1+ε*(Real.log u+1-C) →
        ∀ y∈Icc (-b) b, 0<boundaryRePhase a b u h R lam ε X y := by
  have hRmax := endpointRMax_pos C
  have H (i : Fin 7) : Continuous (fun z : PhaseParameterVector => z i) := continuous_apply i
  obtain ⟨X,hX,HX⟩ := exists_uniform_right_boundary (x₀:=2*endpointRMax C)
    (Rmax:=endpointRMax C) (isCompact_saddleParamDomain C E) (H 0) (H 1) (H 2) (H 3)
    (H 4) (H 5) (H 6) (fun _ hz => (saddleParamDomain_inputs hE hz).1)
    (fun _ hz => by linarith only [(saddleParamDomain_inputs hE hz).2.1])
    (fun _ hz => by linarith only [(saddleParamDomain_inputs hE hz).2.2.1,hRmax])
    (by positivity) hRmax (fun _ hz => (saddleParamDomain_inputs hE hz).2.2.2)
  refine ⟨X,hX,?_⟩
  intro a b u h R lam ε ha hb hu hR he heE hlam hlM hHS hU hA hb₂ hsolve y hy
  obtain ⟨hRL,hRU,huL,huU,hhL,hhU,hbL,hbU⟩ :=
    endpointSaddle_box hR hu hb he heE hlam hlM hHS hU hb₂ hsolve
  let z : PhaseParameterVector := ![a,b,u,h,R,lam,ε]
  have hHU : a≤endpointRMax C := by linarith only [hA,huU,(endpointHMin_pos hE).trans_le hhL]
  have Hlo : parameterLower C E≤z := by
    intro i
    fin_cases i <;> simp [parameterLower,z,ha,hbL,huL,hhL,hRL,he]
    simpa only [one_div] using hlam
  have Hup : z≤parameterUpper C E := by
    intro i
    fin_cases i <;> simp [parameterUpper,z,hHU,hbU,huU,hhU,hRU,hlM,heE]
  have hP : z∈saddleParamDomain C E := by
    change z∈Icc (parameterLower C E) (parameterUpper C E) ∧
      a=u-h ∧ b^2=4*u*h ∧ R=u+h ∧ h*(2+ε*R)=lam*R ∧
      2=R*(1+ε*(Real.log (max (endpointUMin C) u)+1-C))
    refine ⟨⟨Hlo,Hup⟩,hA,hb₂,by linarith only [hU],?_,?_⟩
    · exact (eq_div_iff (by positivity : 2+ε*R≠0)).mp hHS
    · rw [max_eq_right huL]
      simpa only [mul_comm] using (div_eq_iff hR.ne').mp hsolve
  simpa [z] using HX z hP y (by simpa [z] using hy)


/-- At the exceptional limiting height a=y=0, the positive horizontal
derivative has a logarithmically nonintegrable lower bound toward zero. -/
theorem origin_horizontal_deriv_lower {b u h R lam ε x : ℝ}
    (d : PhaseData 0 b u h R lam ε) (hx : 0<x) :
    (2*b/R)*x⁻¹≤deriv (fun z => boundaryRePhase 0 b u h R lam ε z 0) x := by
  let w := cartPoint x 0
  let T := closedStripRoot 0 b w
  let M := phaseM u h R ε w
  have hy : (0:ℝ)∈Icc (-b) b := ⟨by linarith only [d.b_pos],d.b_pos.le⟩
  obtain ⟨hxT,hD⟩ := horizontal_multiplier_bounds d.a_nonneg d.b_pos d.u_pos
    d.h_pos.le d.R_pos d.eps_nonneg hx hy
  have H := congrArg Complex.re (closedStripRoot_sq 0 b w)
  change (T^2).re=(radicand 0 b (cartPoint x 0)).re at H
  rw [radicand_cart_re,pow_two,Complex.mul_re,sub_zero,add_zero,sub_zero] at H
  have hbT : b≤T.re := by
    change x-0≤T.re at hxT
    by_contra! h
    have H' := mul_pos (sub_pos.mpr h) (show 0<b+T.re by linarith only [hx,hxT,d.b_pos])
    nlinarith only [H,H',sq_nonneg T.im,sq_nonneg x]
  have HM := phaseM_re_rational_lower d.u_pos d.h_pos.le d.R_pos d.eps_nonneg (w:=w) (by simpa [w] using hx)
  have HM' : (2/R)*x⁻¹≤M.re := by
    refine le_trans ?_ HM
    simp only [w,Complex.normSq_apply,cartPoint_re,cartPoint_im,mul_zero,add_zero]
    apply le_of_eq
    field_simp [hx.ne',d.R_pos.ne']
  rw [(boundaryRePhase_hasDerivAt_horizontal d hx hy).deriv]
  have Hb := mul_le_mul hbT HM' (by positivity [hx,d.R_pos]) (by linarith only [hbT,d.b_pos])
  exact (show (2*b/R)*x⁻¹≤T.re*M.re by
    convert Hb using 1 <;> ring).trans hD

/-- A negative phase sample at arbitrarily small positive x when the
unregularized left endpoint w=0 is not part of the domain. No joint
singular asymptotic in the parameters is assumed or asserted. -/
theorem origin_has_negative_sample {b u h R lam ε x₀ : ℝ}
    (d : PhaseData 0 b u h R lam ε) (h₀ : 0<x₀) :
    ∃ x∈Ioo 0 x₀, boundaryRePhase 0 b u h R lam ε x 0<0 := by
  let k := 2*b/R
  let f (z : ℝ) := boundaryRePhase 0 b u h R lam ε z 0
  let L (z : ℝ) := f z-k*Real.log z
  have hk : 0<k := by unfold k; positivity [d.b_pos,d.R_pos]
  have hy : (0:ℝ)∈Icc (-b) b := ⟨by linarith only [d.b_pos],d.b_pos.le⟩
  have HD (z : ℝ) (hz : 0<z) :
      HasDerivAt L ((closedStripRoot 0 b (cartPoint z 0)*phaseM u h R ε (cartPoint z 0)).re
        - k*z⁻¹) z :=
    (boundaryRePhase_hasDerivAt_horizontal d hz hy).sub ((Real.hasDerivAt_log hz.ne').const_mul k)
  have Hmon : MonotoneOn L (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun z hz => (HD z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (HD z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have h := interior_subset hz
      change 0<z at h
      rw [(HD z h).deriv,sub_nonneg,← (boundaryRePhase_hasDerivAt_horizontal d h hy).deriv]
      exact origin_horizontal_deriv_lower d h
  let x := x₀*Real.exp (-(1+|f x₀|)/k)
  have harg : -(1+|f x₀|)/k<0 := div_neg_of_neg_of_pos (by linarith only [abs_nonneg (f x₀)]) hk
  have hx : 0<x := by unfold x; positivity
  have hX : x<x₀ := by
    unfold x
    exact mul_lt_of_lt_one_right h₀ (Real.exp_lt_one_iff.mpr harg)
  have H := Hmon (show x∈Ioi 0 from hx) (show x₀∈Ioi 0 from h₀) hX.le
  have hlog : Real.log x=Real.log x₀-(1+|f x₀|)/k := by
    unfold x
    rw [Real.log_mul h₀.ne' (Real.exp_ne_zero _),Real.log_exp,neg_div,sub_eq_add_neg]
  have Halg : k*Real.log x = k*Real.log x₀-(1+|f x₀|) := by
    rw [hlog,mul_sub,mul_div_cancel₀ _ hk.ne']
  change f x-k*Real.log x≤f x₀-k*Real.log x₀ at H
  rw [Halg] at H
  exact ⟨x,⟨hx,hX⟩,by change f x<0; linarith only [H,le_abs_self (f x₀)]⟩


end
end Nuttall.DeficitI.RightStripBoundary

#print axioms Nuttall.DeficitI.RightStripBoundary.left_boundary_neg

#print axioms Nuttall.DeficitI.RightStripBoundary.right_horizontal_deriv_lower

#print axioms Nuttall.DeficitI.RightStripBoundary.exists_uniform_right_boundary

#print axioms Nuttall.DeficitI.RightStripBoundary.exists_uniform_right_boundary_saddles

#print axioms Nuttall.DeficitI.RightStripBoundary.origin_has_negative_sample
