import Nuttall.DeficitICauchyGraphResidue

namespace Nuttall.DeficitII
open Complex Set MeasureTheory Nuttall.DeficitI TruncatedDeformation
open scoped Interval
noncomputable section

/-- Four actual sides, counterclockwise, with the Cauchy denominator
at the original pole and no normalization factor. -/
def c113SquareFlux (h : ℂ → ℂ) (z : ℂ) (T : ℝ) : ℂ :=
  ((∫ x in (-T)..T, h (cartPoint x (-T))/(cartPoint x (-T)-z))+
   (∫ y in (-T)..T, (h (cartPoint T y)/(cartPoint T y-z))*I))-
  ((∫ x in (-T)..T, h (cartPoint x T)/(cartPoint x T-z))+
   (∫ y in (-T)..T, (h (cartPoint (-T) y)/(cartPoint (-T) y-z))*I))

private theorem c113_path_subtract_const {Z : ℝ → ℂ} {a b : ℝ}
    (h : ℂ → ℂ) (v z j : ℂ) (hZ : ContinuousOn Z (uIcc a b))
    (hOff : ∀ t∈uIcc a b, Z t≠z)
    (hI : IntervalIntegrable (fun t => (h (Z t)/(Z t-z))*j) volume a b) :
    (∫ t in a..b, ((h (Z t)-v)/(Z t-z))*j) =
      (∫ t in a..b, (h (Z t)/(Z t-z))*j) -
        v*(∫ t in a..b, (Z t-z)⁻¹*j) := by
  have hc : ContinuousOn (fun t => (Z t-z)⁻¹*j) (uIcc a b) :=
    ((hZ.sub continuousOn_const).inv₀ (fun t ht => sub_ne_zero.mpr (hOff t ht))).mul
      continuousOn_const
  have hEq (t : ℝ) : ((h (Z t)-v)/(Z t-z))*j =
      (h (Z t)/(Z t-z))*j-v*((Z t-z)⁻¹*j) := by
    simp only [sub_div,sub_mul,div_eq_mul_inv,mul_assoc]
  simp_rw [hEq]
  rw [intervalIntegral.integral_sub hI (hc.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul]

/-- Subtraction of the normalization constant changes only the
square term, by its exact residue. The original boundary traces and
the native jump density need not be changed. -/
theorem c113_square_flux_subtract_const (h : ℂ → ℂ) (v z : ℂ) (T : ℝ)
    (hZi : -T<z.im ∧ z.im<T) (hZr : -T<z.re ∧ z.re<T)
    (hB : IntervalIntegrable
      (fun x => h (cartPoint x (-T))/(cartPoint x (-T)-z)) volume (-T) T)
    (hR : IntervalIntegrable
      (fun y => (h (cartPoint T y)/(cartPoint T y-z))*I) volume (-T) T)
    (hU : IntervalIntegrable
      (fun x => h (cartPoint x T)/(cartPoint x T-z)) volume (-T) T)
    (hL : IntervalIntegrable
      (fun y => (h (cartPoint (-T) y)/(cartPoint (-T) y-z))*I) volume (-T) T) :
    c113SquareFlux (fun w => h w-v) z T =
      c113SquareFlux h z T - (2*(Real.pi:ℂ)*I)*v := by
  have hHoriz (y : ℝ) : Continuous (fun x : ℝ => cartPoint x y) :=
    Complex.continuous_ofReal.add continuous_const
  have hVert (x : ℝ) : Continuous (fun y : ℝ => cartPoint x y) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hoH (y : ℝ) (hy : y≠z.im) (t : ℝ) : cartPoint t y≠z :=
    fun ht => hy (by simpa only [cartPoint_im] using congrArg Complex.im ht)
  have hoV (x : ℝ) (hx : x≠z.re) (t : ℝ) : cartPoint x t≠z :=
    fun ht => hx (by simpa only [cartPoint_re] using congrArg Complex.re ht)
  have hb := c113_path_subtract_const h v z 1 (hHoriz (-T)).continuousOn
    (fun t _ => hoH (-T) hZi.1.ne t) (by simpa only [mul_one] using hB)
  have ht := c113_path_subtract_const h v z 1 (hHoriz T).continuousOn
    (fun t _ => hoH T hZi.2.ne' t) (by simpa only [mul_one] using hU)
  have hr := c113_path_subtract_const h v z I (hVert T).continuousOn
    (fun t _ => hoV T hZr.2.ne' t) hR
  have hl := c113_path_subtract_const h v z I (hVert (-T)).continuousOn
    (fun t _ => hoV (-T) hZr.1.ne t) hL
  simp only [mul_one] at hb ht
  have hres := graphStrip_inv_residue
    (L := fun _ => -T) (R := fun _ => T) (l := fun _ => 0) (r := fun _ => 0)
    hZi.1 hZi.2 hZr.1 hZr.2
    (fun y _ => hasDerivAt_const y (-T)) (fun y _ => hasDerivAt_const y T)
    continuousOn_const continuousOn_const
  simp only [graphHorizontal,graphUpward,Complex.ofReal_zero,zero_add] at hres
  simp only [cartPoint,mul_comm Complex.I] at hb ht hr hl hres
  unfold c113SquareFlux
  simp only [cartPoint,mul_comm Complex.I]
  rw [hb,ht,hr,hl]
  linear_combination -v*hres

end
end Nuttall.DeficitII
