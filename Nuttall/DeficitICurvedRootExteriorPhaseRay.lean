import Nuttall.DeficitICurvedRoot
import Nuttall.DeficitIPhysicalPhaseExteriorRay
import Mathlib.Tactic

/-! The root of the *actual moved cut* on each of the two physical
exterior vertical rays. The lower sign is checked on its own ray. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.VerticalRoot

noncomputable section

set_option autoImplicit false

private theorem ray_coordinates (a b σ s : ℝ) :
    let w := exteriorPhaseRayPoint a b σ s
    w.re=a ∧ w.im=σ*(b+s) := by
  simp [exteriorPhaseRayPoint,Complex.mul_re,Complex.mul_im]

/-- Strictly outside an endpoint, the moved-cut root is independent
of the interpolation χ and is exactly the signed exterior root. -/
theorem curvedRoot_eq_exteriorPhaseRoot_on_ray
    {a b σ s : ℝ} {χ : ℝ→ℝ}
    (hb : 0<b) (hs : 0<s) (hσ : σ=1 ∨ σ= -1) :
    let w := exteriorPhaseRayPoint a b σ s
    curvedRoot a b χ w=exteriorPhaseRoot a b σ w := by
  intro w
  obtain ⟨hr,hi⟩ := ray_coordinates a b σ s
  have hUpDown : b<w.im ∨ w.im< -b := by
    rw [show w.im=σ*(b+s) from hi]
    rcases hσ with hσ'|hσ' <;> rw [hσ'] <;> first
    | left; linarith
    | right; linarith
  have hUpper : w≠cartPoint a b := by
    intro H
    have H' := congrArg Complex.im H
    rw [cartPoint_im] at H'
    rcases hUpDown with hU|hD <;> linarith
  have hLower : w≠cartPoint a (-b) := by
    intro H
    have H' := congrArg Complex.im H
    rw [cartPoint_im] at H'
    rcases hUpDown with hU|hD <;> linarith
  have hBand : w.im∉Ioo (-b) b := by
    intro H
    rcases hUpDown with hU|hD
    · exact (not_lt_of_ge hU.le) H.2
    · exact (not_lt_of_ge hD.le) H.1
  have hJ : w∉oldSlit a b := fun H => hBand H.2
  have hU : w∉betweenCuts a b χ := fun H => hBand H.1
  let z := cutRatio a b w
  have hzI : z.im=0 := by
    change (cutRatio a b w).im=0
    rw [cutRatio_im,show w.re=a from hr,sub_self,mul_zero,zero_div]
  have hzR : 0<z.re := by
    change 0<(cutRatio a b w).re
    rw [cutRatio_re_on_vertical (show w.re=a from hr)]
    apply div_pos _ (Complex.normSq_pos.mpr (sub_ne_zero.mpr hLower))
    rcases hUpDown with hUp|hDown
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hz : z=(z.re:ℂ) := by
    apply Complex.ext <;> simp [hzI]
  let K := Real.exp (Real.log z.re/4)
  have hK : 0<K := Real.exp_pos _
  have hGamma : curvedGamma a b χ w=(K:ℂ) := by
    rw [gamma_outside_cuts hb hJ hU]
    change principalQuarter z=(K:ℂ)
    have hl : Complex.log z=(Real.log z.re:ℂ) := by
      conv_lhs => rw [hz]
      exact (Complex.ofReal_log hzR.le).symm
    unfold principalQuarter K
    rw [hl,Complex.ofReal_exp]
    push_cast
    ring
  have hA : 0<σ*(w.im+b) := by
    rw [show w.im=σ*(b+s) from hi]
    rcases hσ with hs'|hs' <;> rw [hs'] <;> nlinarith only [hb,hs]
  have hCurved : 0<σ*(curvedRoot a b χ w).im := by
    rw [curvedRoot,hGamma]
    have hCast : (K:ℂ)^2=((K^2:ℝ):ℂ) := by push_cast <;> rfl
    rw [hCast]
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im,
      cartPoint_im,mul_zero,zero_add,sub_neg_eq_add]
    rw [← mul_assoc]
    exact mul_pos hA (by positivity)
  have hExterior : 0<σ*(exteriorPhaseRoot a b σ w).im := by
    rw [show exteriorPhaseRoot a b σ w=((σ:ℂ)*I)*(Real.sqrt (s*(2*b+s)):ℂ) from
      exteriorPhaseRoot_ray hσ hb hs.le]
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_zero,mul_one,zero_mul,zero_add,add_zero,sub_zero]
    rw [← mul_assoc]
    have hσ₂ : σ*σ=1 := by rcases hσ with hσ'|hσ' <;> rw [hσ'] <;> norm_num
    rw [hσ₂,one_mul]
    exact Real.sqrt_pos.2 (by positivity)
  have hSq : curvedRoot a b χ w^2=exteriorPhaseRoot a b σ w^2 := by
    rw [curvedRoot_square hUpper hLower,exteriorPhaseRoot_sq hσ]
    unfold radicand cartPoint
    simp only [Complex.ofReal_neg]
    linear_combination -((b:ℂ)^2)*Complex.I_sq
  have hf : (curvedRoot a b χ w-exteriorPhaseRoot a b σ w)*
      (curvedRoot a b χ w+exteriorPhaseRoot a b σ w)=0 := by
    linear_combination hSq
  rcases mul_eq_zero.mp hf with hEq|hOpp
  · exact sub_eq_zero.mp hEq
  · have H := congrArg Complex.im hOpp
    simp only [Complex.add_im,Complex.zero_im] at H
    have H' := congrArg (fun x : ℝ => σ*x) H
    simp only [mul_add,mul_zero] at H'
    linarith only [hCurved,hExterior,H']

end

#print axioms Nuttall.DeficitI.curvedRoot_eq_exteriorPhaseRoot_on_ray

end Nuttall.DeficitI
