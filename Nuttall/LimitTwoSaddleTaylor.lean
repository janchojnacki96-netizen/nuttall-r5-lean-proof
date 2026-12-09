import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A symmetric local cubic Taylor estimate for a complex-valued
phase on a real vertical segment. No global smooth extension needed. -/
namespace Nuttall.LimitTwo

open Set Complex

private theorem abs_le_abs_of_mem_uIcc_zero {u v : ℝ} (h : v∈uIcc 0 u) : |v|≤|u| := by
  rcases mem_uIcc.mp h with ⟨h0,hv⟩ | ⟨hv,h0⟩
  · simpa only [abs_of_nonneg h0,abs_of_nonneg (h0.trans hv)] using hv
  · rw [abs_of_nonpos h0,abs_of_nonpos (hv.trans h0)]
    exact neg_le_neg hv

theorem complex_vertical_taylor_cubic {f f₁ f₂ f₃ : ℝ → ℂ} {δ M : ℝ} (hδ : 0≤δ) (hM : 0≤M)
    (h1 : ∀ y∈Icc (-δ) δ, HasDerivAt f (f₁ y) y)
    (h2 : ∀ y∈Icc (-δ) δ, HasDerivAt f₁ (f₂ y) y)
    (h3 : ∀ y∈Icc (-δ) δ, HasDerivAt f₂ (f₃ y) y)
    (hB : ∀ y∈Icc (-δ) δ, ‖f₃ y‖≤M) {y : ℝ} (hy : |y|≤δ) :
    ‖f y-f 0-f₁ 0*(y:ℂ)-f₂ 0*((y:ℂ)^2/2)‖≤M*|y|^3 := by
  let S := Icc (-δ) δ
  let I := uIcc (0:ℝ) y
  let p (u : ℝ) := f u-f 0-f₁ 0*(u:ℂ)-f₂ 0*((u:ℂ)^2/2)
  let p₁ (u : ℝ) := f₁ u-f₁ 0-f₂ 0*(u:ℂ)
  let p₂ (u : ℝ) := f₂ u-f₂ 0
  have hsub : I ⊆ S := fun u hu => abs_le.mp ((abs_le_abs_of_mem_uIcc_zero hu).trans hy)
  have hconv : Convex ℝ I := convex_Icc _ _
  have hzero : (0:ℝ)∈I := left_mem_uIcc
  have hyI : y∈I := right_mem_uIcc
  have hMul (C : ℂ) (u : ℝ) : HasDerivAt (fun u : ℝ => C*(u:ℂ)) C u := by
    simpa only [mul_one,id_eq] using (((hasDerivAt_id (u:ℂ)).const_mul C).comp_ofReal)
  have hSq (C : ℂ) (u : ℝ) : HasDerivAt (fun u : ℝ => C*((u:ℂ)^2/2)) (C*(u:ℂ)) u := by
    have H := ((((hasDerivAt_id (u:ℂ)).pow 2).div_const 2).const_mul C).comp_ofReal
    convert H using 1 <;> simp [id_eq]
  have hD (u : ℝ) (hu : u∈I) : HasDerivAt p (p₁ u) u := by
    have H := (((h1 u (hsub hu)).sub_const (f 0)).sub (hMul (f₁ 0) u)).sub (hSq (f₂ 0) u)
    exact H
  have hD₁ (u : ℝ) (hu : u∈I) : HasDerivAt p₁ (p₂ u) u := by
    exact ((h2 u (hsub hu)).sub_const (f₁ 0)).sub (hMul (f₂ 0) u)
  have hD₂ (u : ℝ) (hu : u∈I) : HasDerivAt p₂ (f₃ u) u :=
    (h3 u (hsub hu)).sub_const (f₂ 0)
  have hP : p 0=0 := by simp [p]
  have hP₁ : p₁ 0=0 := by simp [p₁]
  have hP₂ : p₂ 0=0 := by simp [p₂]
  have H₂ (u : ℝ) (hu : u∈I) : ‖p₂ u‖≤M*|y| := by
    have H := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hD₂ u hu).hasDerivWithinAt)
      (fun u hu => hB u (hsub hu)) hzero hu
    rw [hP₂,sub_zero,sub_zero,Real.norm_eq_abs] at H
    exact H.trans (mul_le_mul_of_nonneg_left (abs_le_abs_of_mem_uIcc_zero hu) hM)
  have H₁ (u : ℝ) (hu : u∈I) : ‖p₁ u‖≤M*|y|^2 := by
    have H := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hD₁ u hu).hasDerivWithinAt) H₂ hzero hu
    rw [hP₁,sub_zero,sub_zero,Real.norm_eq_abs] at H
    exact (H.trans (mul_le_mul_of_nonneg_left (abs_le_abs_of_mem_uIcc_zero hu) (by positivity))).trans_eq (by ring)
  have H := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hD u hu).hasDerivWithinAt) H₁ hzero hyI
  rw [hP,sub_zero,sub_zero,Real.norm_eq_abs] at H
  exact H.trans_eq (by ring)

/-- The cubic estimate plus strictly negative real vertical quadratic
part gives the actual Gaussian domination on a small enough disk. -/
theorem complex_saddle_taylor_curvature {φ d err : ℂ} {y κ M : ℝ} (hκ : 0≤κ)
    (hD : κ≤d.re) (hEq : φ=-d*(y:ℂ)^2+err)
    (hR : ‖err‖≤M*|y|^3) (hY : M*|y|≤κ/2) :
    φ.re≤-(κ/2)*y^2 := by
  have HErr := (le_abs_self err.re).trans ((Complex.abs_re_le_norm _).trans hR)
  have HEq : φ.re=-d.re*y^2+err.re := by
    rw [hEq,← Complex.ofReal_pow]
    simp only [Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,neg_mul]
  rw [show |y|^3=|y| * y^2 by
    calc
      _ = |y| * |y|^2 := by ring
      _ = _ := by rw [sq_abs]] at HErr
  have HX := mul_le_mul_of_nonneg_right hY (sq_nonneg y)
  have HP := mul_le_mul_of_nonneg_right hD (sq_nonneg y)
  linarith only [HErr,HEq,HX,HP]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.complex_vertical_taylor_cubic
#print axioms Nuttall.LimitTwo.complex_saddle_taylor_curvature
