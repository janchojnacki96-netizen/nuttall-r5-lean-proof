import Nuttall.DeficitIOuterReflection
import Mathlib.Analysis.Normed.Group.Bounded

/-! On the actual far-right real line the selected physical root sheet
has real projection strictly between zero and one. Thus both genuine
principal logarithms in the none-branch gauge admit an open complex
germ at real event points; no nonreal logarithm assumption replaces
the actual positive right tail. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.OuterReflection Nuttall.DeficitI.LowerEndpointGraph
open scoped Topology ComplexConjugate

set_option autoImplicit false

private theorem d8_ofReal_atTop_tendsto_cocompact :
    Tendsto (fun x : ℝ => (x:ℂ)) atTop (cocompact ℂ) := by
  apply tendsto_def.2
  intro s hs
  obtain ⟨K,hK,hSub⟩ := mem_cocompact.mp hs
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  filter_upwards [eventually_gt_atTop M] with x hx
  apply hSub
  intro h
  have H := (le_abs_self ((x:ℂ).re)).trans
    ((Complex.abs_re_le_norm (x:ℂ)).trans (hM _ h))
  exact (not_le_of_gt hx) (by simpa only [Complex.ofReal_re] using H)

theorem physical_selectedRootSheet_far_right_real_slit
    {a b u h : ℝ} {χ : ℝ→ℝ}
    (hb : 0<b) (hu : 0<u) (hh : 0<h) (hb₂ : b^2=4*u*h)
    (hχc : ContinuousOn χ (Icc (-b) b))
    (hχ : ∀ y∈Ioo (-b) b, a<χ y)
    (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y) :
    ∀ᶠ x : ℝ in atTop,
      let p := rootSheet a u (x:ℂ) (curvedRoot a b χ (x:ℂ))
      0<p.re ∧ p.re<1 := by
  let T (z : ℂ) := curvedRoot a b χ z
  have hInf := (curvedRoot_at_infinity hb hχc hχ).comp d8_ofReal_atTop_tendsto_cocompact
  have hReLim : Tendsto (fun x : ℝ => (T (x:ℂ)/(x:ℂ)).re) atTop (𝓝 (1:ℝ)) := by
    simpa only [T,Function.comp_def,Complex.one_re] using (Complex.continuous_re.tendsto (1:ℂ)).comp hInf
  have hPosEvent : ∀ᶠ x : ℝ in atTop, 0<(T (x:ℂ)/(x:ℂ)).re :=
    hReLim.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hPosEvent,eventually_gt_atTop (max 0 (a+h))] with x hx hxR
  have hx₀ : 0<x := (le_max_left _ _).trans_lt hxR
  have hxA : a+h<x := (le_max_right _ _).trans_lt hxR
  have hTPos : 0<(T (x:ℂ)).re := by
    rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] at hx
    exact (mul_pos_iff_of_pos_right (inv_pos.mpr hx₀)).mp hx
  have hN₁ : (x:ℂ)≠cartPoint a b := by
    intro H
    have HH := congrArg Complex.im H
    simp only [Complex.ofReal_im,cartPoint_im] at HH
    linarith only [HH,hb]
  have hN₂ : (x:ℂ)≠cartPoint a (-b) := by
    intro H
    have HH := congrArg Complex.im H
    simp only [Complex.ofReal_im,cartPoint_im] at HH
    linarith only [HH,hb]
  have hTIm : (T (x:ℂ)).im=0 := by
    have H := curvedRoot_conj (w := (x:ℂ)) hEven hN₁ hN₂
    rw [Complex.conj_ofReal] at H
    have HH := congrArg Complex.im H
    simp only [Complex.conj_im] at HH
    change (T (x:ℂ)).im= -(T (x:ℂ)).im at HH
    linarith only [HH]
  have hSq : (T (x:ℂ)).re^2=(x-a)^2+b^2 := by
    have hRootSq : T (x:ℂ)^2=((x:ℂ)-cartPoint a b)*((x:ℂ)-cartPoint a (-b)) :=
      curvedRoot_square (χ := χ) hN₁ hN₂
    have h : (T (x:ℂ)^2).re=(((x:ℂ)-cartPoint a b)*((x:ℂ)-cartPoint a (-b))).re :=
      congrArg Complex.re hRootSq
    simp only [pow_two,Complex.mul_re,hTIm,zero_mul,sub_zero,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,cartPoint_re,cartPoint_im,zero_sub] at h
    nlinarith only [h]
  have hL : x-a < (T (x:ℂ)).re := by
    have hSq' : (x-a)^2<(T (x:ℂ)).re^2 := by nlinarith only [hSq,sq_pos_of_pos hb]
    by_contra! H
    have hN := mul_nonneg (sub_nonneg.mpr H) (show 0≤x-a+(T (x:ℂ)).re by linarith only [hxA,hh,hTPos])
    nlinarith only [hN,hSq']
  have hR : (T (x:ℂ)).re < x-a+2*u := by
    have hB : b^2 < 4*u*(x-a+u) := by
      rw [hb₂]
      exact mul_lt_mul_of_pos_left (by linarith only [hxA,hu]) (by positivity)
    have hSq' : (T (x:ℂ)).re^2<(x-a+2*u)^2 := by nlinarith only [hSq,hB]
    by_contra! H
    have hN := mul_nonneg (sub_nonneg.mpr H)
      (show 0≤(T (x:ℂ)).re+(x-a+2*u) by linarith only [hTPos,hxA,hh,hu])
    nlinarith only [hN,hSq']
  have hP : (rootSheet a u (x:ℂ) (T (x:ℂ))).re=(a-x+(T (x:ℂ)).re)/(2*u) := by
    unfold rootSheet
    rw [show 2*(u:ℂ)=((2*u:ℝ):ℂ) by push_cast <;> rfl,div_eq_mul_inv,←Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.add_re,Complex.sub_re,div_eq_mul_inv]
  change 0<(rootSheet a u (x:ℂ) (T (x:ℂ))).re ∧ (rootSheet a u (x:ℂ) (T (x:ℂ))).re<1
  rw [hP]
  have hU : 0<2*u := by positivity
  exact ⟨div_pos (by linarith only [hL]) hU,
    (div_lt_iff₀ hU).mpr (by linarith only [hR])⟩

end Nuttall.DeficitI
