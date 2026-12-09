import Nuttall.LimitTwoMellinFrozenSymbol
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Exact no-pole finite contour identities for the actual frozen
Mellin integrand. The bend stays left of zero. -/
namespace Nuttall.LimitTwo

open Complex Set MeasureTheory
open scoped Interval

noncomputable def frozenMellinIntegrand (S : Finset ℕ) (q a : ℕ) (t Z : ℝ) (z : ℂ) : ℂ :=
  z^a*frozenThetaInverseSymbol S q t z*mellinModeFactor Z z*Complex.exp (z*(t:ℂ))

private theorem differentiableAt_frozenMellinIntegrand_of_GammaRegular {S : Finset ℕ} {q a : ℕ} {t Z : ℝ}
    (hZ : 0<Z) {z : ℂ} (hz : z≠0)
    (hReg : ∀ n : ℕ, (5-z)/4≠-(n:ℂ)) :
    DifferentiableAt ℂ (frozenMellinIntegrand S q a t Z) z := by
  have HP : DifferentiableAt ℂ (fun z : ℂ => z^a) z := by fun_prop
  have hInv : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) z := differentiableAt_id.inv hz
  have HS : DifferentiableAt ℂ (frozenThetaInverseSymbol S q t) z := by
    unfold frozenThetaInverseSymbol
    apply DifferentiableAt.fun_sum
    intro l hl
    exact (hInv.pow l).const_mul _
  have hA : DifferentiableAt ℂ (fun z : ℂ => -(1+z)/8) z := by fun_prop
  have hB : DifferentiableAt ℂ (fun z : ℂ => (5-z)/4) z := by fun_prop
  have hGamma : DifferentiableAt ℂ Complex.Gamma ((5-z)/4) := Complex.differentiableAt_Gamma _ hReg
  have hC : DifferentiableAt ℂ (fun z : ℂ => (Z:ℂ)^((z-1)/4)) z := by
    have E : ∀ z : ℂ, (Z:ℂ)^((z-1)/4) = Complex.exp (Complex.log (Z:ℂ)*((z-1)/4)) :=
      fun _ => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hZ.ne') _
    simp_rw [E]
    fun_prop
  have HT : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z*(t:ℂ))) z := by fun_prop
  exact ((HP.mul HS).mul ((hA.mul (hGamma.comp z hB)).mul hC)).mul HT

theorem differentiableAt_frozenMellinIntegrand {S : Finset ℕ} {q a : ℕ} {t Z : ℝ}
    (hZ : 0<Z) {z : ℂ} (hz : z≠0) (hRe : z.re<5) :
    DifferentiableAt ℂ (frozenMellinIntegrand S q a t Z) z := by
  apply differentiableAt_frozenMellinIntegrand_of_GammaRegular hZ hz
  intro n hn
  have H := congrArg Complex.re hn
  have J : 0 ≤ (n:ℝ) := by positivity
  simp at H
  linarith only [H,J,hRe]

/-- At nonreal heights no Gamma pole can be met, even far to the right
of the vertical strip used in the initial deformation. -/
theorem differentiableAt_frozenMellinIntegrand_of_im_ne_zero {S : Finset ℕ} {q a : ℕ}
    {t Z : ℝ} (hZ : 0<Z) {z : ℂ} (hz : z.im≠0) :
    DifferentiableAt ℂ (frozenMellinIntegrand S q a t Z) z := by
  have h₀ : z≠0 := fun H => hz (by simp [H])
  apply differentiableAt_frozenMellinIntegrand_of_GammaRegular hZ h₀
  intro n hn
  have H := congrArg Complex.im hn
  simp at H
  exact hz H

noncomputable def mellinHorizontal (f : ℂ → ℂ) (u v Y : ℝ) : ℂ :=
  ∫ x : ℝ in u..v, f ((x:ℂ)+(Y:ℂ)*Complex.I)

noncomputable def mellinVertical (f : ℂ → ℂ) (σ y₀ y₁ : ℝ) : ℂ :=
  ∫ y : ℝ in y₀..y₁, f ((σ:ℂ)+(y:ℂ)*Complex.I)

/-- No residue arises on any closed rectangle below the Gamma poles
whose interior and edges omit the origin. -/
theorem frozenMellin_rectangle_eq_zero {S : Finset ℕ} {q a : ℕ} {t Z : ℝ} (hZ : 0<Z)
    {u v lo hi : ℝ} (hu : u<5) (hv : v<5)
    (h₀ : 0 ∉ uIcc u v ∨ 0 ∉ uIcc lo hi) :
    let f := frozenMellinIntegrand S q a t Z
    mellinHorizontal f u v lo - mellinHorizontal f u v hi +
      Complex.I • mellinVertical f v lo hi - Complex.I • mellinVertical f u lo hi = 0 := by
  intro f
  let z : ℂ := ⟨u,lo⟩
  let w : ℂ := ⟨v,hi⟩
  have HD : DifferentiableOn ℂ f (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    intro ξ hξ
    have hRe : ξ.re < 5 :=
      (show ξ.re ∈ Icc (min u v) (max u v) from hξ.1).2.trans_lt (max_lt hu hv)
    have hξ₀ : ξ≠0 := by
      rintro rfl
      exact h₀.elim (fun H => H hξ.1) (fun H => H hξ.2)
    exact (differentiableAt_frozenMellinIntegrand hZ hξ₀ hRe).differentiableWithinAt
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w HD


/-- The finite rectangular adjustment through a nonreal saddle
does not need any restriction on the real endpoints. -/
theorem frozenMellin_rectangle_eq_zero_off_real {S : Finset ℕ} {q a : ℕ} {t Z : ℝ}
    (hZ : 0<Z) {u v lo hi : ℝ} (h₀ : 0 ∉ uIcc lo hi) :
    let f := frozenMellinIntegrand S q a t Z
    mellinHorizontal f u v lo - mellinHorizontal f u v hi +
      Complex.I • mellinVertical f v lo hi - Complex.I • mellinVertical f u lo hi = 0 := by
  intro f
  let z : ℂ := ⟨u,lo⟩
  let w : ℂ := ⟨v,hi⟩
  have HD : DifferentiableOn ℂ f (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    intro ξ hξ
    have hIm : ξ.im ≠ 0 := fun H => h₀ (H ▸ hξ.2)
    exact (differentiableAt_frozenMellinIntegrand_of_im_ne_zero hZ hIm).differentiableWithinAt
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w HD

private theorem uIcc_not_zero_of_neg {a b : ℝ} (ha : a<0) (hb : b<0) :
    0 ∉ uIcc a b := by
  intro H
  have H' : (0:ℝ) ≤ max a b := (show (0:ℝ) ∈ Icc (min a b) (max a b) from H).2
  exact (not_lt_of_ge H') (max_lt ha hb)

private theorem uIcc_not_zero_of_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    0 ∉ uIcc a b := by
  intro H
  have H' : min a b ≤ (0:ℝ) := (show (0:ℝ) ∈ Icc (min a b) (max a b) from H).1
  exact (not_lt_of_ge H') (lt_min ha hb)

private theorem frozenMellinHorizontal_intervalIntegrable {S : Finset ℕ} {q a : ℕ} {t Z : ℝ} (hZ : 0<Z)
    {u v Y : ℝ} (hu : u<5) (hv : v<5) (hY : Y≠0) :
    IntervalIntegrable (fun x : ℝ => frozenMellinIntegrand S q a t Z ((x:ℂ)+(Y:ℂ)*Complex.I)) volume u v := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hI : ((x:ℂ)+(Y:ℂ)*Complex.I).im = Y := by simp [Complex.add_im,Complex.mul_im]
  have hN : (x:ℂ)+(Y:ℂ)*Complex.I ≠ 0 := fun E => hY (by simpa [E] using hI.symm)
  have hX₀ : x<5 :=
    (show x∈Icc (min u v) (max u v) from hx).2.trans_lt (max_lt hu hv)
  have hX : ((x:ℂ)+(Y:ℂ)*Complex.I).re < 5 := by simpa [Complex.add_re,Complex.mul_re] using hX₀
  have HC : Continuous (fun x : ℝ => (x:ℂ)+(Y:ℂ)*Complex.I) := by fun_prop
  apply ContinuousAt.continuousWithinAt
  exact ContinuousAt.comp (f := fun x : ℝ => (x:ℂ)+(Y:ℂ)*Complex.I)
    (differentiableAt_frozenMellinIntegrand hZ hN hX).continuousAt HC.continuousAt

private theorem frozenMellinVertical_intervalIntegrable_neg {S : Finset ℕ} {q a : ℕ}
    {t Z : ℝ} (hZ : 0<Z) {σ lo hi : ℝ} (hσ : σ<0) :
    IntervalIntegrable (fun y : ℝ => frozenMellinIntegrand S q a t Z ((σ:ℂ)+(y:ℂ)*Complex.I)) volume lo hi := by
  apply ContinuousOn.intervalIntegrable
  intro y hy
  have hR : ((σ:ℂ)+(y:ℂ)*Complex.I).re = σ := by simp [Complex.add_re,Complex.mul_re]
  have hN : (σ:ℂ)+(y:ℂ)*Complex.I ≠ 0 := fun E => hσ.ne (by simpa [E] using hR.symm)
  have hX : ((σ:ℂ)+(y:ℂ)*Complex.I).re < 5 := by rw [hR]; linarith
  have HC : Continuous (fun y : ℝ => (σ:ℂ)+(y:ℂ)*Complex.I) := by fun_prop
  apply ContinuousAt.continuousWithinAt
  exact ContinuousAt.comp (f := fun y : ℝ => (σ:ℂ)+(y:ℂ)*Complex.I)
    (differentiableAt_frozenMellinIntegrand hZ hN hX).continuousAt HC.continuousAt

/-- Exact finite version of the contour deformation, with a square
left detour rather than a semicircle. It stays off all poles even
if the left wall is far beyond the original inversion line.
The two far horizontal joins are retained here and must still
be sent to zero to use the improper contour. -/
theorem frozenMellin_contour_left_detour_finite {S : Finset ℕ} {q a : ℕ} {t Z : ℝ} (hZ : 0<Z)
    {L σ B H : ℝ} (hLσ : L<σ) (hσ : σ<0) (hB : 0<B) (hBH : B<H) :
    let f := frozenMellinIntegrand S q a t Z
    Complex.I • mellinVertical f σ (-H) H =
      Complex.I • mellinVertical f 0 (-H) (-B) - mellinHorizontal f L 0 (-B) +
      Complex.I • mellinVertical f L (-B) B + mellinHorizontal f L 0 B +
      Complex.I • mellinVertical f 0 B H +
      mellinHorizontal f σ 0 (-H) - mellinHorizontal f σ 0 H := by
  intro f
  have hL : L<0 := hLσ.trans hσ
  have hH : 0<H := hB.trans hBH
  have hL5 : L<5 := by linarith
  have hσ5 : σ<5 := by linarith
  have h05 : (0:ℝ)<5 := by norm_num
  have HA := frozenMellin_rectangle_eq_zero (S:=S) (q:=q) (a:=a) (t:=t) hZ hσ5 h05
    (Or.inr (uIcc_not_zero_of_neg (neg_lt_zero.mpr hH) (neg_lt_zero.mpr hB)))
  have HB := frozenMellin_rectangle_eq_zero (S:=S) (q:=q) (a:=a) (t:=t) hZ hσ5 h05
    (Or.inr (uIcc_not_zero_of_pos hB hH))
  have HC := frozenMellin_rectangle_eq_zero (S:=S) (q:=q) (a:=a) (t:=t) hZ hL5 hσ5
    (lo := -B) (hi := B) (Or.inl (uIcc_not_zero_of_neg hL hσ))
  have HX (Y : ℝ) (hY : Y≠0) :
      mellinHorizontal f L σ Y+mellinHorizontal f σ 0 Y=mellinHorizontal f L 0 Y :=
    intervalIntegral.integral_add_adjacent_intervals
      (frozenMellinHorizontal_intervalIntegrable hZ hL5 hσ5 hY)
      (frozenMellinHorizontal_intervalIntegrable hZ hσ5 h05 hY)
  have HY (x y z : ℝ) :
      mellinVertical f σ x y + mellinVertical f σ y z = mellinVertical f σ x z :=
    intervalIntegral.integral_add_adjacent_intervals
      (frozenMellinVertical_intervalIntegrable_neg hZ hσ)
      (frozenMellinVertical_intervalIntegrable_neg hZ hσ)
  have Hpart : mellinVertical f σ (-H) (-B) + mellinVertical f σ (-B) B +
      mellinVertical f σ B H = mellinVertical f σ (-H) H := by
    rw [HY,HY]
  change _ = _ at HA HB HC
  rw [← Hpart,← HX (-B) (neg_ne_zero.mpr hB.ne'),← HX B hB.ne']
  simp only [smul_eq_mul] at HA HB HC ⊢
  linear_combination -HA-HB+HC

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.frozenMellin_rectangle_eq_zero
#print axioms Nuttall.LimitTwo.frozenMellin_contour_left_detour_finite

#print axioms Nuttall.LimitTwo.frozenMellin_rectangle_eq_zero_off_real
