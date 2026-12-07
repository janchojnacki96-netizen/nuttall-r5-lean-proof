import Nuttall.LimitTwoInverseMomentTonelli
import Nuttall.LimitTwoTodaTailDerivative

/-! Exact normalization of the central first-mode integral in §8. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set
open scoped BigOperators Matrix

private theorem vandermonde_exp_shift {p : ℕ} (u : Fin p → ℝ) (t : ℝ) :
    (Matrix.vandermonde fun i => Real.exp (4*(u i+t))).det =
      Real.exp (4*t*(∑ i : Fin p, (i.val:ℕ))) *
        (Matrix.vandermonde fun i => Real.exp (4*u i)).det := by
  let v : Fin p → ℝ := fun i => Real.exp (4*u i)
  let c : ℝ := Real.exp (4*t)
  have E : (Matrix.vandermonde fun i => Real.exp (4*(u i+t)))ᵀ =
      Matrix.of (fun i j => c^i.val * ((Matrix.vandermonde v)ᵀ) i j) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, v, c]
    rw [show 4*(u j+t) = 4*u j+4*t by ring, Real.exp_add, mul_pow, mul_comm]
  rw [← Matrix.det_transpose (Matrix.vandermonde fun i => Real.exp (4*(u i+t))),
    E, Matrix.det_mul_column, Matrix.det_transpose,
    Finset.prod_pow_eq_pow_sum, show c = Real.exp (4*t) from rfl, ← Real.exp_nat_mul]
  congr 1
  congr 1
  ring

private theorem vandermonde_exp_product_nonneg {p : ℕ} (u : Fin p → ℝ) :
    0 ≤ (Matrix.vandermonde u).det *
      (Matrix.vandermonde fun i => Real.exp (4*u i)).det := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
  apply Finset.prod_nonneg
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_nonneg
  intro j _
  rcases le_total (u i) (u j) with H|H
  · exact mul_nonneg (sub_nonneg.mpr H)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr H)
      (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))

/-- Scale of the central Γ-normalized mass under the coordinate shift. -/
noncomputable def todaCentralScale (p n : ℕ) (t : ℝ) : ℝ :=
  Real.exp ((5*(p:ℝ)+4*(∑ i : Fin p, (i.val:ℕ)))*t) / ((n+p).factorial:ℝ)

private theorem todaCentralScale_pos (p n : ℕ) (t : ℝ) :
    0 < todaCentralScale p n t := by unfold todaCentralScale; positivity

theorem todaDensity_integrate_gamma_shift {p n : ℕ} (u : Fin p → ℝ) (hu : ∀ i, 0 ≤ u i)
    (t : ℝ) :
    (∫ y in Ioi (0:ℝ), todaTailDensity p n ((fun i => u i+t),y) t) =
      todaCentralScale p n t * inverseMomentCubeDensity (Real.pi*Real.exp (4*t)) n u := by
  let X := Real.pi*Real.exp (4*t)
  let V := (Matrix.vandermonde u).det
  let W := (Matrix.vandermonde fun i => Real.exp (4*u i)).det
  let E := ∏ i : Fin p, u i^n * Real.exp (5*u i-X*Real.exp (4*u i))
  have hVW : V*W = |V| * |W| := by
    rw [← abs_mul, abs_of_nonneg (vandermonde_exp_product_nonneg u)]
  have he (i : Fin p) : Real.exp (5*(u i+t)-Real.pi*Real.exp (4*(u i+t))) =
      Real.exp (5*t)*Real.exp (5*u i-X*Real.exp (4*u i)) := by
    rw [← Real.exp_add]
    congr 1
    rw [show 4*(u i+t) = 4*t+4*u i by ring, Real.exp_add]
    dsimp [X]
    ring
  have Epoint (y : ℝ) :
      todaTailDensity p n ((fun i => u i+t),y) t =
        (todaCentralScale p n t * E * (|V| * |W|)) *
          (y^n*(nodePolynomial u).eval y*Real.exp (-y)) := by
    unfold todaTailDensity todaCentralScale
    simp only [todaTailFactor, todaTailPower, add_sub_cancel_right,
      nodePolynomial_eval, Matrix.det_vandermonde_add, vandermonde_exp_shift]
    have H (i : Fin p) : max 0 (u i) = u i := max_eq_right (hu i)
    simp_rw [H, show ∀ i : Fin p, y-(u i+t)+t = y-u i by intro i; ring, he,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul]
    dsimp only [E, V, W] at *
    rw [Finset.prod_mul_distrib, ← hVW]
    rw [show (5*(p:ℝ)+4*(↑(∑ i : Fin p, i.val):ℝ))*t =
      4*t*(↑(∑ i : Fin p, i.val):ℝ) + (p:ℝ)*(5*t) by ring, Real.exp_add]
    ring
  simp_rw [Epoint]
  rw [integral_const_mul]
  change _ = todaCentralScale p n t * ((E*(|V| * |W|))*polyGammaIntegral 0 (nodePolynomial u) n)
  change (todaCentralScale p n t * E * (|V| * |W|)) *
    polyGammaIntegral 0 (nodePolynomial u) n = _
  ring
/-- The central piece of the fixed-domain density, integrated first in Y. -/
noncomputable def todaCentralMass (p n : ℕ) (B t : ℝ) : ℝ :=
  ∫ s in Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B),
    ∫ y in Ioi (0:ℝ), todaTailDensity p n (s,y) t

theorem todaCentralMass_eq {p n : ℕ} (hn : 0 < n) {B t : ℝ} (ht : 0 ≤ t) :
    todaCentralMass p n B t = todaCentralScale p n t *
      ∫ u in Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B-t),
        inverseMomentCubeDensity (Real.pi*Real.exp (4*t)) n u := by
  let C := Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B)
  let D := Icc (fun _ : Fin p => t) (fun _ => B)
  let U := Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B-t)
  let F (s : Fin p → ℝ) := ∫ y in Ioi (0:ℝ), todaTailDensity p n (s,y) t
  let e := MeasurableEquiv.addRight (fun _ : Fin p => t)
  have he : MeasurePreserving e volume volume := ⟨e.measurable, map_add_right_eq_self volume _⟩
  have hpre : e ⁻¹' D = U := by
    ext u
    change (∀ i, t ≤ u i+t) ∧ (∀ i, u i+t ≤ B) ↔ (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ B-t)
    constructor <;> intro H <;> exact ⟨fun i => by linarith [H.1 i], fun i => by linarith [H.2 i]⟩
  have htr := he.restrict_preimage (s := D) measurableSet_Icc
  rw [hpre] at htr
  have hDC : D ⊆ C := fun _ h => ⟨fun i => ht.trans (h.1 i), h.2⟩
  have hz : ∀ s ∈ C \ D, F s = 0 := by
    intro s hs
    have H : ∃ i, s i < t := by
      by_contra! h
      exact hs.2 ⟨h,hs.1.2⟩
    obtain ⟨i,hi⟩ := H
    have Hzero (y : ℝ) : todaTailDensity p n (s,y) t = 0 := by
      unfold todaTailDensity
      have hh : todaTailFactor n y (s i) t = 0 := by
        unfold todaTailFactor todaTailPower
        rw [max_eq_left (sub_nonpos.mpr hi.le), zero_pow hn.ne', zero_mul]
      have Hprod : (∏ j : Fin p, todaTailFactor n y (s j) t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hh
      rw [Hprod, mul_zero]
    simp [F, Hzero]
  change (∫ s in C, F s) = _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hDC hz,
      ← htr.integral_comp' F, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  exact todaDensity_integrate_gamma_shift u hu.1 t

/-- Positive explicit denominator for comparison with the §8 tail,
with exactly the same factorial normalization. -/
theorem todaCentralMass_lower {p n : ℕ} (hp : 0 < p) (hn : 0 < n) {B t : ℝ}
    (ht : 0 ≤ t) (hB : 2 ≤ B-t)
    (hcut : B-t ≤ ((n+p+1:ℕ):ℝ)/4*Real.exp (-2)) :
    Real.exp (-6-(p:ℝ)*(Real.pi*Real.exp (4*t))*Real.exp 8) *
        (1/(2*(p:ℝ)))^(p*p)/(2*((n+p).factorial:ℝ)) ≤ todaCentralMass p n B t := by
  let X := Real.pi*Real.exp (4*t)
  let A := Real.exp (-6-(p:ℝ)*X*Real.exp 8)*(1/(2*(p:ℝ)))^(p*p)/2
  have hs : (1:ℝ)/((n+p).factorial:ℝ) ≤ todaCentralScale p n t := by
    unfold todaCentralScale
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.one_le_exp
    positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  rw [todaCentralMass_eq hn ht]
  calc
    _ = (1/((n+p).factorial:ℝ))*A := by dsimp [A, X]; ring
    _ ≤ todaCentralScale p n t*A := mul_le_mul_of_nonneg_right hs hA
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverseMoment_cube_mass_lower hp
      (show 0 ≤ X by dsimp [X]; positivity) hB hcut) (todaCentralScale_pos p n t).le

/-- Relative bounds for the fixed-domain tail and the two derivatives
using the explicit, equally normalized central denominator. -/
theorem todaTail_relative_to_central {p n : ℕ} (hp : 0 < p) (hn : 2 < n)
    {B t : ℝ} (ht : 0 < t) (hB : 2 ≤ B-t)
    (hcut : B-t ≤ ((n+p+1:ℕ):ℝ)/4*Real.exp (-2))
    (hstart : 4*((n:ℝ)+6+10*p)*B ≤ Real.pi*Real.exp (4*B)) :
    let D := (n:ℝ)+6+10*p
    let P := (p:ℝ)*((n:ℝ)+1)
    let U := Real.exp (D*Real.log (1+D)/4-Real.pi/2)/(2*Real.pi)
    let J := Real.exp (-(3/4)*(Real.pi*Real.exp (4*B)))/(3*(Real.pi*Real.exp (4*B)))
    let K := (1+P)^2*((p:ℝ)*J*U^(p-1)*(2:ℝ)^(p+1))
    let D₀ := Real.exp (-6-(p:ℝ)*(Real.pi*Real.exp (4*t))*Real.exp 8) *
      (1/(2*(p:ℝ)))^(p*p)/(2*((n+p).factorial:ℝ))
    let Z := fun x => ∫ z, todaTailDensity p n z x ∂todaTailMeasure p B
    0 < todaCentralMass p n B t ∧
      |Z t| / todaCentralMass p n B t ≤ K/D₀ ∧
      |deriv Z t| / todaCentralMass p n B t ≤ K/D₀ ∧
      |deriv (deriv Z) t| / todaCentralMass p n B t ≤ K/D₀ := by
  dsimp only
  have H := todaCentralMass_lower hp (by omega : 0 < n) ht.le hB hcut
  have hD₀ : 0 < Real.exp (-6-(p:ℝ)*(Real.pi*Real.exp (4*t))*Real.exp 8) *
      (1/(2*(p:ℝ)))^(p*p)/(2*((n+p).factorial:ℝ)) := by positivity
  have hC := hD₀.trans_le H
  have W := todaTail_integral_derivative_bounds hn (by linarith : 1/4 ≤ B) ht hstart
  dsimp only at W
  exact ⟨hC,
    (div_le_div_of_nonneg_right W.1 hC.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans W.1) hD₀ H),
    (div_le_div_of_nonneg_right W.2.1 hC.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans W.2.1) hD₀ H),
    (div_le_div_of_nonneg_right W.2.2 hC.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans W.2.2) hD₀ H)⟩

#print axioms todaTail_relative_to_central
#print axioms todaCentralMass_eq
#print axioms todaCentralMass_lower
end Nuttall.LimitTwo
