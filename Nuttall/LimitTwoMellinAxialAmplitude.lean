import Nuttall.LimitTwoMellinAmplitudeLimit

/-! Polynomial scalar amplitude budget on the complete positive
imaginary ray above a fixed scaled clearance from zero. -/
namespace Nuttall.LimitTwo

open Complex Filter
open scoped Topology

theorem mellinLocalAmplitude_poly_bound_of_sector {b η : ℝ} (hb : 0<b)
    (hη : 0<η) (hη₁ : η≤1) (X : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ a : ℕ in atTop, ∀ z : ℂ, b≤‖z‖ →
      (2*η-1)*‖(a:ℂ)*(-z/4)‖ ≤ ((a:ℂ)*(-z/4)).re →
      ∀ x : ℝ, |x|≤X → ‖mellinLocalAmplitude a z x‖≤C*(1+‖z‖)^2 := by
  let s : ℝ := 5/4
  let K : ℝ := (s+2)*s^2+s*(s+1/2)+1/(4*η)
  let D := 4*K/b
  let E := (-(Real.log (2/Real.pi)-X)/4+D)
  let C := Real.sqrt (2*Real.pi)*Real.exp E/8
  have hK : 0<K := by unfold K s; positivity
  have hD : 0<D := by unfold D; positivity
  have hC : 0<C := by unfold C; positivity [Real.pi_pos]
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (10/b)),eventually_ge_atTop (1:ℕ)] with a hA ha z hy hSector x hx
  let y := ‖z‖
  let W := (a:ℂ)*(-z/4)
  have hy₀ : 0<y := hb.trans_le hy
  have ha₁ : 1≤(a:ℝ) := by exact_mod_cast ha
  have ha₀ : 0<(a:ℝ) := zero_lt_one.trans_le ha₁
  have hZN : ‖z‖=y := rfl
  have hWN : ‖W‖=(a:ℝ)*y/4 := by
    unfold W
    rw [norm_mul,Complex.norm_natCast,norm_div,norm_neg,hZN]
    norm_num
    ring
  have hWpos : 0<‖W‖ := by rw [hWN]; positivity
  have hW₀ : W≠0 := norm_pos_iff.mp hWpos
  have hWL : max 1 (2*s)≤‖W‖ := by
    unfold s
    norm_num
    rw [hWN]
    have H₁ := (div_le_iff₀ hb).mp hA
    have H₂ := mul_le_mul_of_nonneg_left hy ha₀.le
    linarith only [H₁,H₂]
  have HG := (Gamma_pos_shift_eq_sectorStirling (η:=η) (s:=s) hη
    hη₁ hSector hW₀ (by unfold s; norm_num) hWL).2
  have HErr : (gammaSectorStirlingShiftRemainder W s).re≤D := by
    apply (le_abs_self _).trans
    apply (Complex.abs_re_le_norm _).trans
    apply HG.trans
    change K/‖W‖≤D
    rw [hWN]
    have H : b/4≤(a:ℝ)*y/4 := by
      have HB := mul_le_mul_of_nonneg_right ha₁ hy₀.le
      linarith only [hy,HB]
    exact (div_le_div_of_nonneg_left hK.le (by positivity) H).trans_eq (by unfold D; ring)
  have hInv : ‖(a:ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_natCast,inv_le_one₀ ha₀]
    exact ha₁
  have hL : ‖-(z+(a:ℂ)⁻¹)/8‖≤(1+y)/8 := by
    rw [norm_div,norm_neg]
    norm_num
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (norm_add_le _ _).trans (by linarith only [hZN,hInv])
  have hNorm : ‖-z/4‖=y/4 := by rw [norm_div,norm_neg,hZN]; norm_num
  have hRpow : (y/4)^(3/4:ℝ) ≤ 1+y := by
    rcases le_total (y/4) 1 with hy4 | hy4
    · exact (Real.rpow_le_one (by positivity) hy4 (by norm_num)).trans (by linarith only [hy₀])
    · exact (Real.rpow_le_self_of_one_le hy4 (by norm_num)).trans (by linarith only [hy₀])
  have hX : -X≤x := by linarith only [neg_le_abs x,hx]
  unfold mellinLocalAmplitude
  change ‖-(z+(a:ℂ)⁻¹)/8*(Real.sqrt (2*Real.pi):ℂ)*
    Complex.exp ((3/4:ℂ)*Complex.log (-z/4)-
      ((Real.log (2/Real.pi):ℂ)+(x:ℂ))/4+gammaSectorStirlingShiftRemainder W s)‖≤_
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.add_re,Complex.sub_re,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hExp :
      Real.exp (((3/4:ℂ)*Complex.log (-z/4)).re-
        (((Real.log (2/Real.pi):ℂ)+(x:ℂ))/4).re+(gammaSectorStirlingShiftRemainder W s).re) ≤
        (1+y)*Real.exp E := by
    rw [show (3/4:ℂ)=((3/4:ℝ):ℂ) by norm_num, Complex.mul_re,
      show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,
      Complex.ofReal_re,Complex.ofReal_re,Complex.log_re]
    push_cast
    have hNorm' : ‖-z/((4:ℝ):ℂ)‖=y/4 := by exact hNorm
    rw [hNorm]
    calc
      _ ≤ Real.exp (Real.log (y/4)*(3/4)+E) := by
        apply Real.exp_le_exp.mpr
        unfold E
        linarith only [hX,HErr]
      _ = (y/4)^(3/4:ℝ)*Real.exp E := by
        rw [Real.exp_add,Real.rpow_def_of_pos (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hRpow (Real.exp_pos _).le
  calc
    _ ≤ ((1+y)/8*Real.sqrt (2*Real.pi))*((1+y)*Real.exp E) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)) hExp
      · positivity
      · positivity
    _ = _ := by unfold C; ring


theorem mellinLocalAmplitude_axial_poly_bound {b : ℝ} (hb : 0<b) (X : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ a : ℕ in atTop, ∀ y≥b, ∀ x : ℝ, |x|≤X →
      ‖mellinLocalAmplitude a ((y:ℂ)*Complex.I) x‖≤C*(1+y)^2 := by
  obtain ⟨C,hC,H⟩ := mellinLocalAmplitude_poly_bound_of_sector hb
    (by norm_num : 0<(1/2:ℝ)) (by norm_num) X
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with a HA y hy x hx
  let z := (y:ℂ)*Complex.I
  have hZN : ‖z‖=y := by simp [z,abs_of_pos (hb.trans_le hy)]
  have hZR : z.re=0 := by simp [z,Complex.mul_re]
  have hWR : ((a:ℂ)*(-z/4)).re=0 := by
    rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.mul_re,Complex.div_ofReal_re]
    simp [hZR]
  have HS : (2*(1/2:ℝ)-1)*‖(a:ℂ)*(-z/4)‖≤((a:ℂ)*(-z/4)).re := by norm_num [hWR]
  simpa only [hZN] using HA z (by rwa [hZN]) HS x hx

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellinLocalAmplitude_axial_poly_bound
