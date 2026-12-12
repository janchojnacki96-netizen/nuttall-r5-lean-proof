import Nuttall.DeficitIPhysicalMellinGLevel
import Nuttall.DeficitIPhysicalPhaseExteriorRay
import Mathlib.Tactic

/-! Exact oriented G sum on the *exterior* vertical rays. The two
sheets have zero real part there, so the open right-strip argument
does not apply. Use opposite imaginary half-axes for log p + log(-m). -/
namespace Nuttall.DeficitI

open Complex
open Nuttall.DeficitI.VerticalRoot Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.RightStripPhase

noncomputable section

set_option autoImplicit false

private theorem ray_log_mul_right {x y : ℂ} (hx : 0<x.re) (hy : 0<y.re) :
    Complex.log (x*y)=Complex.log x+Complex.log y := by
  have hArgx := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  have hArgy := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  have hnx := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hx))
  have hny := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hy))
  exact (Complex.log_mul_eq_add_log_iff hnx hny).2
    ⟨by linarith only [hArgx.1,hArgy.1],by linarith only [hArgx.2,hArgy.2]⟩

private theorem ray_log_mul_opposite_imaginary {x y : ℂ}
    (hx : x.re=0) (hy : y.re=0) (hxy : x.im*y.im<0) :
    Complex.log (x*y)=Complex.log x+Complex.log y := by
  have hnx : x≠0 := by intro H; simp [H] at hxy
  have hny : y≠0 := by intro H; simp [H] at hxy
  have hArg : x.arg+y.arg=0 := by
    by_cases hxp : 0<x.im
    · have hyn : y.im<0 := by
        by_contra! H
        exact (not_lt_of_ge (mul_nonneg hxp.le H)) hxy
      rw [(Complex.arg_eq_pi_div_two_iff).2 ⟨hx,hxp⟩,
        (Complex.arg_eq_neg_pi_div_two_iff).2 ⟨hy,hyn⟩]
      ring
    · have hxn : x.im<0 := by
        have h₀ : x.im≠0 := by intro H; simp [H] at hxy
        exact lt_of_le_of_ne (le_of_not_gt hxp) h₀
      have hyp : 0<y.im := by
        by_contra! H
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hxn.le H)) hxy
      rw [(Complex.arg_eq_neg_pi_div_two_iff).2 ⟨hx,hxn⟩,
        (Complex.arg_eq_pi_div_two_iff).2 ⟨hy,hyp⟩]
      ring
  exact (Complex.log_mul_eq_add_log_iff hnx hny).2
    ⟨by rw [hArg]; linarith [Real.pi_pos],by rw [hArg]; linarith [Real.pi_pos]⟩

/-- The principal cuts of the two root sheets are preserved. In
particular the normalization on the companion sheet is log(-m),
not log(m). Both physical signs use the same real level. -/
theorem physical_exterior_orientedG_sum_eq_mellin_potential
    {a b u h R lam ε σ s : ℝ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hs : 0 ≤ s)
    (hσ : σ=1 ∨ σ= -1) (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hsolve : 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2))) :
    let w := exteriorPhaseRayPoint a b σ s
    let T := exteriorPhaseRoot a b σ w
    let v := rootSheet a u w T
    let m := rootSheet a u w (-T)
    orientedG u h R lam ε 1 w v + orientedG u h R lam ε (-1) w m =
      physicalMellinPotential ε w+(orientedMellinLevel a u h R lam ε:ℂ) := by
  intro w T v m
  have hWr : w.re=a := by unfold w; simp [exteriorPhaseRayPoint,Complex.mul_re]
  have hWi : w.im=σ*(b+s) := by unfold w; simp [exteriorPhaseRayPoint,Complex.mul_im]
  have hTr : T.re=0 := by
    rw [show T=((σ:ℂ)*I)*(Real.sqrt (s*(2*b+s)):ℂ) from exteriorPhaseRoot_ray hσ hb hs]
    simp [Complex.mul_re,Complex.mul_im]
  have hDen : 2*(u:ℂ)=((2*u:ℝ):ℂ) := by push_cast; ring
  have hVr : v.re=0 := by
    unfold v rootSheet
    rw [hDen,Complex.div_ofReal_re]
    simp [Complex.sub_re,Complex.add_re,hWr,hTr]
  have hMr : m.re=0 := by
    unfold m rootSheet
    rw [hDen,Complex.div_ofReal_re]
    simp [Complex.sub_re,Complex.add_re,hWr,hTr]
  have hMNeg : (-m).re=0 := by simp [hMr]
  have hT : T^2=radicand a b w := exteriorPhaseRoot_sq hσ w
  have hAC : (a:ℂ)=(u:ℂ)-(h:ℂ) := by exact_mod_cast ha
  have hbC : (b:ℂ)^2=4*(u:ℂ)*(h:ℂ) := by exact_mod_cast hb₂
  have hu₀ : (u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hSumA : (u:ℂ)*(v+m)=(a:ℂ)-w := by
    dsimp only [v,m,rootSheet]
    field_simp [hu₀] <;> ring
  have hProd : (u:ℂ)*(v*m)=-(h:ℂ) := by
    change T^2=(w-(a:ℂ))^2+(b:ℂ)^2 at hT
    dsimp only [v,m,rootSheet]
    field_simp [hu₀]
    rw [hbC] at hT
    linear_combination -hT
  have hw₀ : w≠0 := by
    intro H
    rw [H,Complex.zero_im] at hWi
    rcases hσ with hσ'|hσ' <;> rw [hσ'] at hWi <;> nlinarith only [hWi,hb,hs]
  have hBoth : (1-v)*(1-m)=w/(u:ℂ) := by
    apply (eq_div_iff hu₀).2
    linear_combination hProd-hSumA-hAC
  have hNeg : v*(-m)=((h/u:ℝ):ℂ) := by
    rw [Complex.ofReal_div]
    apply (eq_div_iff hu₀).2
    linear_combination -hProd
  have hViMi : v.im*(-m).im<0 := by
    have H := congrArg Complex.re hNeg
    simp only [Complex.mul_re,hVr,hMNeg,zero_mul,zero_sub,Complex.ofReal_re] at H
    linarith only [H,div_pos hh hu]
  have hv₁ : 0<(1-v).re := by simp [Complex.sub_re,hVr]
  have hm₁ : 0<(1-m).re := by simp [Complex.sub_re,hMr]
  have hLp : Complex.log (1-v)+Complex.log (1-m)=
      Complex.log w-(Real.log u:ℂ) := by
    rw [←ray_log_mul_right hv₁ hm₁,hBoth,div_eq_mul_inv,←Complex.ofReal_inv,
      Complex.log_mul_ofReal _ (inv_pos.mpr hu) _ hw₀,Real.log_inv]
    push_cast <;> ring
  have hLm : Complex.log v+Complex.log (-m)=((Real.log (h/u):ℝ):ℂ) := by
    rw [←ray_log_mul_opposite_imaginary hVr hMNeg hViMi,hNeg,
      ←Complex.ofReal_log (div_nonneg hh.le hu.le)]
  have hSolveC := congrArg (fun r : ℝ => (r:ℂ)) hsolve
  push_cast at hSolveC
  calc
    _ =
        (((2/R-ε):ℝ):ℂ)*((u:ℂ)*(v+m)) +
          (2-(ε:ℂ)*w)*(Complex.log (1-v)+Complex.log (1-m)) -
          (lam:ℂ)*(Complex.log v+Complex.log (-m)) +
          2*((lam*Real.log h:ℝ):ℂ)-2*((ε*h:ℝ):ℂ) := by
      unfold orientedG
      simp only [one_mul,neg_one_mul]
      push_cast <;> ring
    _ = _ := by
      rw [hSumA,hLp,hLm,Real.log_div hh.ne' hu.ne']
      unfold physicalMellinPotential orientedMellinLevel
      rw [Real.log_mul hh.ne' hu.ne']
      push_cast
      linear_combination -w*hSolveC

end

#print axioms Nuttall.DeficitI.physical_exterior_orientedG_sum_eq_mellin_potential

end Nuttall.DeficitI
