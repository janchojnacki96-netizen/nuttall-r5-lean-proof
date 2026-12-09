import Nuttall.LimitTwoMellinConnector
import Nuttall.LimitTwoMellinConjugate

/-! Exact scaling and upper/lower pairing for the full bent contour. -/
namespace Nuttall.LimitTwo

open Complex Set MeasureTheory Filter
open scoped Interval ComplexConjugate Topology

/-- The two whole open/closed rays are conjugate, not just finite
segments. The one endpoint does not affect either integral. -/
theorem frozenMellin_lower_ray_eq_conj_upper {S : Finset ℕ} {q a : ℕ} {t Z : ℝ}
    (hZ : 0<Z) {B : ℝ} (hB : 0<B) :
    let f := frozenMellinIntegrand S q a t Z
    (∫ y in Iic (-B), f ((y:ℂ)*Complex.I)) =
       conj (∫ y in Ioi B, f ((y:ℂ)*Complex.I)) := by
  intro f
  have hLow : IntegrableOn (fun y : ℝ => f ((y:ℂ)*Complex.I)) (Iic (-B)) := by
    have H := frozenMellin_integrableOn_vertical_of_dist_zero (S:=S) (q:=q) (a:=a) (t:=t)
      hZ (show (0:ℝ)≤0 by norm_num) hB measurableSet_Iic (s:=Iic (-B)) (fun y hy => by
        have H : B≤|y| := by linarith only [show y≤-B from hy,neg_le_abs y]
        simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using H)
    simpa using H
  have hUp : IntegrableOn (fun y : ℝ => f ((y:ℂ)*Complex.I)) (Ioi B) := by
    have H := frozenMellin_integrableOn_vertical_of_dist_zero (S:=S) (q:=q) (a:=a) (t:=t)
      hZ (show (0:ℝ)≤0 by norm_num) hB measurableSet_Ioi (s:=Ioi B) (fun y hy => by
        have H : B≤|y| := (le_of_lt (show B<y from hy)).trans (le_abs_self y)
        simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using H)
    simpa using H
  have HLo := intervalIntegral_tendsto_integral_Iic (-B) hLow tendsto_neg_atTop_atBot
  have HUp := intervalIntegral_tendsto_integral_Ioi B hUp tendsto_id
  have HC := (Complex.continuous_conj.tendsto _).comp HUp
  apply tendsto_nhds_unique HLo
  apply HC.congr
  intro y
  simpa only [Function.comp_def,id_eq,mellinVertical,Complex.ofReal_zero,zero_add] using
    (frozenMellin_vertical_conj S q a t hZ 0 B y).symm

theorem mellinHorizontal_scale (f : ℂ → ℂ) (a u v Y : ℝ) :
    (a:ℝ) • mellinHorizontal (fun z => (f ((a:ℂ)*z))) u v Y =
      mellinHorizontal f (a*u) (a*v) (a*Y) := by
  unfold mellinHorizontal
  have E (x : ℝ) : (a:ℂ)*((x:ℂ)+(Y:ℂ)*Complex.I) =
      ((a*x:ℝ):ℂ)+((a*Y:ℝ):ℂ)*Complex.I := by push_cast; ring
  simp_rw [E]
  exact intervalIntegral.smul_integral_comp_mul_left
    (fun x : ℝ => f ((x:ℂ)+((a*Y:ℝ):ℂ)*Complex.I)) a

theorem mellinVertical_scale (f : ℂ → ℂ) (a X lo hi : ℝ) :
    (a:ℝ) • mellinVertical (fun z => f ((a:ℂ)*z)) X lo hi =
      mellinVertical f (a*X) (a*lo) (a*hi) := by
  unfold mellinVertical
  have E (y : ℝ) : (a:ℂ)*((X:ℂ)+(y:ℂ)*Complex.I) =
      ((a*X:ℝ):ℂ)+((a*y:ℝ):ℂ)*Complex.I := by push_cast; ring
  simp_rw [E]
  exact intervalIntegral.smul_integral_comp_mul_left
    (fun y : ℝ => f (((a*X:ℝ):ℂ)+(y:ℂ)*Complex.I)) a

theorem squareDetourIntegral_scale (f : ℂ → ℂ) (a b : ℝ) :
    a • squareDetourIntegral (fun z => f ((a:ℂ)*z)) b =
      squareDetourIntegral f (a*b) := by
  unfold squareDetourIntegral
  rw [smul_add,smul_add,smul_neg,smul_comm a Complex.I,
    mellinHorizontal_scale,mellinVertical_scale,mellinHorizontal_scale,mul_neg,mul_zero]

theorem upper_ray_scale (f : ℂ → ℂ) {a : ℝ} (ha : 0<a) (b : ℝ) :
    a • (∫ y in Ioi b, f ((a:ℂ)*((y:ℂ)*Complex.I))) =
      ∫ y in Ioi (a*b), f ((y:ℂ)*Complex.I) := by
  have E (y : ℝ) : (a:ℂ)*((y:ℂ)*Complex.I)=((a*y:ℝ):ℂ)*Complex.I := by push_cast; ring
  simp_rw [E]
  exact MeasureTheory.integral_comp_mul_left_Ioi' (fun y : ℝ => f ((y:ℂ)*Complex.I)) b ha

/-- Scale both the integrand and dz, pair the two half-rays by
conjugation, and keep the signed square detour. This is still exact. -/
theorem frozenMellin_line_eq_scaled_upper_and_detour {S : Finset ℕ} {q a : ℕ}
    {t Z b σ : ℝ} (ha : 0<a) (hZ : 0<Z) (hb : 0<b)
    (hσ : σ<0) (hLσ : -(a:ℝ)*b<σ) :
    let f := frozenMellinIntegrand S q a t Z
    let F := fun z => f ((a:ℂ)*z)
    let U := ∫ y in Ioi b, F ((y:ℂ)*Complex.I)
    (∫ y : ℝ, f ((σ:ℂ)+(y:ℂ)*Complex.I)) =
      (a:ℝ) • (conj U+U+Complex.I⁻¹*squareDetourIntegral F b) := by
  intro f F U
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have haB : 0<(a:ℝ)*b := mul_pos haR hb
  have H := frozenMellin_contour_left_detour (S:=S) (q:=q) (a:=a) (t:=t)
    hZ (L:= -((a:ℝ)*b)) (by simpa only [neg_mul] using hLσ) hσ haB
  change Complex.I • (∫ y : ℝ, f ((σ:ℂ)+(y:ℂ)*Complex.I)) =
    Complex.I • (∫ y in Iic (-((a:ℝ)*b)), f ((y:ℂ)*Complex.I)) -
    mellinHorizontal f (-((a:ℝ)*b)) 0 (-((a:ℝ)*b)) +
    Complex.I • mellinVertical f (-((a:ℝ)*b)) (-((a:ℝ)*b)) ((a:ℝ)*b) +
    mellinHorizontal f (-((a:ℝ)*b)) 0 ((a:ℝ)*b) +
    Complex.I • (∫ y in Ioi ((a:ℝ)*b), f ((y:ℂ)*Complex.I)) at H
  have HL := frozenMellin_lower_ray_eq_conj_upper (S:=S) (q:=q) (a:=a) (t:=t) hZ haB
  change (∫ y in Iic (-((a:ℝ)*b)), f ((y:ℂ)*Complex.I)) =
    conj (∫ y in Ioi ((a:ℝ)*b), f ((y:ℂ)*Complex.I)) at HL
  rw [HL,← upper_ray_scale f haR b] at H
  change Complex.I • (∫ y : ℝ, f ((σ:ℂ)+(y:ℂ)*Complex.I)) = _ at H
  have H' : Complex.I • (∫ y : ℝ, f ((σ:ℂ)+(y:ℂ)*Complex.I)) =
    Complex.I • conj ((a:ℝ) • U)+squareDetourIntegral f ((a:ℝ)*b)+Complex.I • ((a:ℝ) • U) := by
    change Complex.I • (∫ y : ℝ, f ((σ:ℂ)+(y:ℂ)*Complex.I)) =
      Complex.I • conj ((a:ℝ) • U) -
      mellinHorizontal f (-((a:ℝ)*b)) 0 (-((a:ℝ)*b)) +
      Complex.I • mellinVertical f (-((a:ℝ)*b)) (-((a:ℝ)*b)) ((a:ℝ)*b) +
      mellinHorizontal f (-((a:ℝ)*b)) 0 ((a:ℝ)*b) + Complex.I • ((a:ℝ) • U) at H
    rw [H]
    unfold squareDetourIntegral
    abel
  rw [← squareDetourIntegral_scale f (a:ℝ) b] at H'
  have E : conj ((a:ℝ) • U) = (a:ℝ) • conj U := by simp [Complex.real_smul]
  rw [E] at H'
  apply (mul_left_cancel₀ Complex.I_ne_zero)
  rw [← smul_eq_mul, H']
  simp only [smul_eq_mul,Complex.real_smul,Complex.ofReal_natCast]
  have hI : Complex.I*Complex.I⁻¹=1 := mul_inv_cancel₀ Complex.I_ne_zero
  linear_combination (-(a:ℂ)*squareDetourIntegral F b)*hI

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.frozenMellin_line_eq_scaled_upper_and_detour
