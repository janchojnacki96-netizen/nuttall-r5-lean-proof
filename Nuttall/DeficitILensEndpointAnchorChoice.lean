import Nuttall.DeficitICurvedCauchyDeformation
import Nuttall.DeficitILowerEndpointGraph
import Nuttall.DeficitIEndpointPositivity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Unverified recovery candidate for the pointwise C44 bank anchor.
The input bank and level are the two actual collar outputs; no new
choice of either square root or physical local phase is made.
-/

namespace Nuttall.DeficitI.LensEndpointAnchorChoice

open Complex Set
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph

noncomputable section

private theorem sign_sq {s : ℝ} (hs : s=1 ∨ s= -1) : s*s=1 := by
  rcases hs with rfl | rfl <;> norm_num

private theorem principalAnchorRoot_data {z : ℂ}
    (harg : z.arg < Real.pi) (hne : z ≠ 0) :
    let p := Complex.exp (Complex.log z/2)
    p^2=z ∧ 0<p.re := by
  intro p
  have hi : (Complex.log z/2).im=z.arg/2 := by
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
  have hs : p^2=z := by
    unfold p
    rw [← Complex.exp_nat_mul _ 2,
      show ((2:ℕ):ℂ)*(Complex.log z/2)=Complex.log z by ring,
      Complex.exp_log hne]
  have hlo := Complex.neg_pi_lt_arg z
  refine ⟨hs,?_⟩
  unfold p
  rw [Complex.exp_re,hi]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (by constructor <;> linarith))

/-- The exact chartScale is in the inward signed quadrant. -/
theorem chartScale_inward_quadrant {H : ℂ → ℂ} {σ : ℝ} {ξ : ℂ}
    (hσ : σ=1 ∨ σ= -1) (hQ : 0<(chartQ H ξ).re) :
    let S := chartScale H ((σ:ℂ)*(Real.pi:ℂ)*I) ξ
    0<S.re ∧ σ*S.im<0 := by
  intro S
  let g := (Complex.log (chartQ H ξ)-(σ:ℂ)*(Real.pi:ℂ)*I)/3
  have hi : g.im=((chartQ H ξ).arg-σ*Real.pi)/3 := by
    unfold g
    rw [show (3:ℂ)=((3:ℝ):ℂ) by norm_num, Complex.div_ofReal_im]
    simp [Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.log_im]
  have hlo := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hQ)
  have hhi := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hQ)
  change 0 < (Complex.exp g).re ∧ σ*(Complex.exp g).im<0
  rw [Complex.exp_re,Complex.exp_im]
  rcases hσ with hp | hp
  · rw [hp] at hi ⊢
    have h0 : g.im < 0 := by linarith [Real.pi_pos]
    have h1 : -(Real.pi/2)<g.im := by linarith [Real.pi_pos]
    have hsin : Real.sin g.im < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt h0 (by linarith [Real.pi_pos])
    refine ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨h1,?_⟩),?_⟩
    · linarith [Real.pi_pos]
    · simpa only [one_mul] using (mul_neg_of_pos_of_neg (Real.exp_pos g.re) hsin)
  · rw [hp] at hi ⊢
    have h0 : 0 < g.im := by linarith [Real.pi_pos]
    have h1 : g.im < Real.pi/2 := by linarith [Real.pi_pos]
    have hsin : 0 < Real.sin g.im :=
      Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
    refine ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_,h1⟩),?_⟩
    · linarith [Real.pi_pos]
    · exact mul_neg_of_neg_of_pos (by norm_num) (mul_pos (Real.exp_pos g.re) hsin)

private theorem endpointRootFactor_quadrant
    {b σ : ℝ} {c ξ : ℂ}
    (hb : 0<b) (hσ : σ=1 ∨ σ= -1) (hroom : ‖ξ‖<‖c‖) :
    let Rf := rootFactor c (endpointFactor b σ) ξ
    0<Rf.re ∧ 0<σ*Rf.im := by
  intro Rf
  let z := 1+ξ/c
  let E := Complex.exp (Complex.log z/2)
  have hc : c≠0 := norm_pos_iff.mp ((norm_nonneg ξ).trans_lt hroom)
  have hz₁ : ‖ξ/c‖<1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hc)]
    exact hroom
  have hz : 0<z.re := by
    have h := (Complex.abs_re_le_norm (ξ/c)).trans_lt hz₁
    simp only [z,Complex.add_re,Complex.one_re]
    linarith [(abs_lt.mp h).1]
  have hzne : z≠0 := by
    intro h
    simpa [h] using hz
  obtain ⟨hEs,hEr⟩ := principalAnchorRoot_data
    ((Complex.arg_lt_pi_iff).mpr (Or.inl hz.le)) hzne
  change E^2=z at hEs
  change 0<E.re at hEr
  have hD : 0<E.re*E.re-E.im*E.im := by
    have hEq := congrArg Complex.re hEs
    rw [pow_two,Complex.mul_re] at hEq
    linarith only [hEq,hz]
  have hAbs : |E.im|<E.re := by
    apply (sq_lt_sq₀ (abs_nonneg _) hEr.le).mp
    rw [sq_abs]
    nlinarith only [hD]
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hAbs
  have hsb : 0<Real.sqrt b := Real.sqrt_pos.2 hb
  change 0 < (endpointFactor b σ * E).re ∧ 0 < σ*(endpointFactor b σ * E).im
  rcases hσ with hs|hs
  · rw [hs]
    simp only [endpointFactor,Complex.mul_re,Complex.mul_im,one_mul]
    constructor <;> nlinarith only [mul_pos hsb (sub_pos.mpr hhi), mul_pos hsb (show 0<E.re+E.im by linarith)]
  · rw [hs]
    simp only [endpointFactor,Complex.mul_re,Complex.mul_im,neg_one_mul]
    constructor <;> nlinarith only [mul_pos hsb (sub_pos.mpr hhi), mul_pos hsb (show 0<E.re+E.im by linarith)]

private theorem inward_lift_quadrant {σ : ℝ} {v Rf : ℂ}
    (hσ : σ=1 ∨ σ= -1)
    (hR : 0<Rf.re) (hI : 0<σ*Rf.im)
    (hP : 0<(v*Rf).re) (hV : σ*(v^2).im<0) :
    0<v.re ∧ σ*v.im<0 := by
  have hN : v.re*(σ*v.im)<0 := by
    rw [pow_two,Complex.mul_im] at hV
    nlinarith only [hV]
  have hP' : 0<v.re*Rf.re-(σ*v.im)*(σ*Rf.im) := by
    rw [Complex.mul_re] at hP
    rcases hσ with hs|hs <;> simpa [hs] using hP
  by_cases hvr : 0<v.re
  · refine ⟨hvr,?_⟩
    exact neg_of_mul_neg_right hN hvr.le
  · have hvr' : v.re≤0 := le_of_not_gt hvr
    have hvi : 0≤σ*v.im := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hvr' h.le)) hN
    linarith only [hP',mul_nonpos_of_nonpos_of_nonneg hvr' hR.le,mul_nonneg hvi hI.le]

/-- At a point on an actual collar bank, verify the positive root of L
and the exact phase identity on the same sheet. Left bank has s=-1. -/
theorem actual_bank_anchor_choice
    {a b u h R lam ε σ s : ℝ} {χ : ℝ→ℝ} {H : ℂ→ℂ} {w : ℂ}
    (hb : 0<b) (hσ : σ=1 ∨ σ= -1) (hs : s=1 ∨ s= -1)
    (hy : w.im∈Ioo (-b) b) (hx : a<w.re)
    (hbank : (s=1 ∧ χ w.im<w.re) ∨ (s= -1 ∧ w.re<χ w.im)) :
    let A := endpointPoint a b σ
    let c := 2*(A-(a:ℂ))
    let B₀ := endpointFactor b σ
    let ξ := w-A
    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let l := chartL H κ ξ
    let T := curvedRoot a b χ w
    let v := T/rootFactor c B₀ ξ
    ‖ξ‖<‖c‖ → 0<(chartQ H ξ).re → 0<(-σ*s)*l.im →
    v^2=ξ ∧
    coverL H κ v=Complex.exp (Complex.log l/2) ∧
    phaseWithRoot a u h R lam ε w T=physicalLocalPhase a u h R lam ε A c B₀ v := by
  intro A c B₀ ξ κ l T v hroom hQ hlevel
  let Rf := rootFactor c B₀ ξ
  let S := chartScale H κ ξ
  let V := stripRoot a b w/Rf
  have hss : s*s=1 := sign_sq hs
  have hssC : (s:ℂ)^2=1 := by
    have hr : s^2 = 1 := by simpa only [pow_two] using hss
    exact_mod_cast hr
  have hc : c≠0 := norm_pos_iff.mp ((norm_nonneg ξ).trans_lt hroom)
  have hB : B₀^2=c := by
    rcases hσ with hv|hv <;>
      apply Complex.ext <;>
      simp [B₀,c,A,endpointFactor,endpointPoint,hv,pow_two,Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [Real.sq_sqrt hb.le]
  have hd : 1+ξ/c≠0 := by
    intro he
    have hD : ‖ξ/c‖<1 := by rw [norm_div,div_lt_one (norm_pos_iff.mpr hc)]; exact hroom
    have hneg : ξ/c=(-1:ℂ) := by linear_combination he
    simpa [hneg] using hD
  have hRfsq : Rf^2=c+ξ := rootFactor_square hc hB hd
  obtain ⟨hRfr,hRfi⟩ := endpointRootFactor_quadrant hb hσ hroom
  have hRfr' : 0<Rf.re := hRfr
  have hRf : Rf≠0 := by intro he; simpa [he] using hRfr'
  have hTs : T=(s:ℂ)*stripRoot a b w := by
    rcases hbank with ⟨hb',hside⟩|⟨hb',hside⟩
    · rw [hb']
      simpa only [Complex.ofReal_one,one_mul] using
        (curvedRoot_right_eq (χ:=χ) hb ⟨hy,hx,hside⟩)
    · rw [hb']
      simpa using (curvedRoot_between_eq (χ:=χ) hb ⟨hy,hx,hside⟩)
  obtain ⟨hStripSq,hStripPos⟩ := stripRoot_data (a:=a) hy
  have hA : A-(a:ℂ)=(σ:ℂ)*(b:ℂ)*I := by
    apply Complex.ext <;>
      simp [A,endpointPoint,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  have htip : (A-(a:ℂ))^2= -(b:ℂ)^2 := by
    rw [hA,mul_pow,mul_pow,Complex.I_sq]
    rcases hσ with hv|hv <;> rw [hv] <;> push_cast <;> ring
  have hrad : radicand a b w=ξ*(c+ξ) := by
    unfold radicand ξ c
    linear_combination htip
  have hVsq : V^2=ξ := by
    unfold V
    rw [div_pow,hStripSq,hrad,←hRfsq,mul_div_cancel_right₀ _ (pow_ne_zero 2 hRf)]
  have hVim : σ*(V^2).im<0 := by
    rw [hVsq]
    rcases hσ with hv|hv
    · simpa [ξ,A,endpointPoint,hv,Complex.sub_im] using (sub_neg.mpr hy.2)
    · have hi : 0<w.im+b := by linarith only [hy.1]
      simpa [ξ,A,endpointPoint,hv,Complex.sub_im,sub_neg_eq_add] using (neg_lt_zero.mpr hi)
  have hVProd : 0<(V*Rf).re := by
    dsimp [V]
    rw [div_mul_cancel₀ _ hRf]
    exact hStripPos
  obtain ⟨hVr,hVi⟩ := inward_lift_quadrant hσ hRfr hRfi hVProd hVim
  obtain ⟨hSr,hSi⟩ := chartScale_inward_quadrant (H:=H) hσ hQ
  have hViS : σ*(V*S).im<0 := by
    rw [Complex.mul_im]
    change 0 < S.re at hSr
    change σ*S.im<0 at hSi
    have h1 := mul_neg_of_pos_of_neg hVr hSi
    have h2 := mul_neg_of_neg_of_pos hVi hSr
    nlinarith only [h1,h2]
  have hv : v=(s:ℂ)*V := by
    change T/Rf=(s:ℂ)*(stripRoot a b w/Rf)
    rw [hTs,mul_div_assoc]
  have hvsq : v^2=ξ := by rw [hv,mul_pow,hssC,hVsq,one_mul]
  let p := coverL H κ v
  have hpval : p=(s:ℂ)*(V*S) := by
    change v*chartScale H κ (v^2)=_
    rw [hvsq,hv,mul_assoc]
  have hpsq : p^2=l := by
    change (coverL H κ v)^2=l
    rw [coverL_square,hvsq]
  have hSame : 0<(-σ*s)*p.im := by
    rw [hpval, Complex.im_ofReal_mul]
    have hm : (-σ*s)*(s*(V*S).im)=-(σ*(V*S).im) := by
      calc
        _ = -(σ*(s*s)*(V*S).im) := by ring
        _ = _ := by rw [hss,mul_one]
    rw [hm]
    exact neg_pos.mpr hViS
  have hPr : 0<p.re := by
    have hL : (-σ*s)*l.im=2*p.re*((-σ*s)*p.im) := by
      rw [←hpsq,pow_two,Complex.mul_im]
      ring
    rw [hL] at hlevel
    have hprod : 0<2*(p.re*((-σ*s)*p.im)) := by
      simpa only [mul_assoc] using hlevel
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hprod (by norm_num)) hSame.le
  have hi : l.im≠0 := by intro he; simp [he] at hlevel
  have hne : l≠0 := fun he => hi (by simp [he])
  obtain ⟨hqSq,hqRe⟩ := principalAnchorRoot_data
    ((Complex.arg_lt_pi_iff).mpr (Or.inr hi)) hne
  let q := Complex.exp (Complex.log l/2)
  have hprod : (p-q)*(p+q)=0 := by
    change q^2=l at hqSq
    linear_combination hpsq-hqSq
  have hpq : p=q := by
    rcases mul_eq_zero.mp hprod with hpq|hpq
    · exact sub_eq_zero.mp hpq
    · have hre := congrArg Complex.re hpq
      change 0<q.re at hqRe
      simp only [Complex.add_re,Complex.zero_re] at hre
      linarith only [hre,hPr,hqRe]
  have hW : A+v^2=w := by rw [hvsq]; unfold ξ; ring
  have hTR : v*Rf=T := by
    change (T/Rf)*Rf=T
    exact div_mul_cancel₀ _ hRf
  have hT' : v*rootFactor c B₀ (v^2)=T := by
    rw [hvsq]
    exact hTR
  refine ⟨hvsq,hpq,?_⟩
  unfold phaseWithRoot physicalLocalPhase liftedG liftedSheet rootSheet
  rw [hW]
  simp only [one_mul,neg_one_mul,neg_mul,hT']

end

#print axioms Nuttall.DeficitI.LensEndpointAnchorChoice.chartScale_inward_quadrant
#print axioms Nuttall.DeficitI.LensEndpointAnchorChoice.actual_bank_anchor_choice

end Nuttall.DeficitI.LensEndpointAnchorChoice
