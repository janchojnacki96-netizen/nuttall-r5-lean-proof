import Nuttall.LimitTwoTodaCentralMass
import Nuttall.LimitTwoTodaPointCurvature
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Pointwise curvature for the actual gamma-integrated central
node density, with the fixed physical nodes s. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set
open scoped BigOperators

noncomputable def todaCentralNodePrefactor {p : ℕ} (s : Fin p → ℝ) : ℝ :=
  (Matrix.vandermonde s).det *
    (Matrix.vandermonde (fun i => Real.exp (4*s i))).det *
    ∏ i : Fin p, Real.exp (5*s i-Real.pi*Real.exp (4*s i))

theorem todaCentralNodePrefactor_nonneg {p : ℕ} (s : Fin p → ℝ) :
    0 ≤ todaCentralNodePrefactor s := by
  unfold todaCentralNodePrefactor
  exact mul_nonneg (vandermonde_exp_product_nonneg s) (by positivity)

noncomputable def todaCentralNodeDensity {p : ℕ} (s : Fin p → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  todaShiftedGammaWeight (fun i => s i-t) n (todaCentralNodePrefactor s) 0

/-- Integrate the exact shifted gamma coordinate without any division
by a Vandermonde, including repeated and zero-density nodes. -/
theorem todaCentralNodeDensity_eq_nested {p : ℕ} (s : Fin p → ℝ) (n : ℕ) (t : ℝ) :
    (∫ y in Ioi (0:ℝ), todaTailDensity p n (s,y) t) =
      todaCentralNodeDensity s n t := by
  let u (i : Fin p) := s i-t
  let c := todaCentralNodePrefactor s
  let P := ∏ i : Fin p, (max 0 (u i))^n
  let F : ℝ := (n+p).factorial
  have E (y : ℝ) :
      todaTailDensity p n (s,y) t =
        c*P * (((∏ i : Fin p, (y-u i))*(y^n*Real.exp (-y)))/F) := by
    unfold todaTailDensity todaTailFactor todaTailPower
    have HH (i : Fin p) : y-s i+t=y-u i := by dsimp [u]; ring
    simp only [HH]
    rw [Finset.prod_mul_distrib]
    unfold c P F todaCentralNodePrefactor u
    ring
  simp_rw [E,integral_const_mul,integral_div]
  unfold todaCentralNodeDensity todaShiftedGammaWeight
  simp only [add_zero]
  change _ = c*P*normalizedGammaFactor u n
  unfold normalizedGammaFactor subsetGamma polyGammaIntegral
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  simp only [F,mul_assoc,mul_left_comm,mul_comm]

theorem todaCentralMass_eq_node_integral {p : ℕ} (n : ℕ) (B t : ℝ) :
    todaCentralMass p n B t =
      ∫ s in Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B), todaCentralNodeDensity s n t := by
  unfold todaCentralMass
  simp_rw [todaCentralNodeDensity_eq_nested]

/-- Reflection of the common shift is exact, hence the second
logarithmic derivative is unchanged. -/
theorem todaCentralNodeDensity_log_curvature {p q : ℕ} (s : Fin p → ℝ) {t B : ℝ}
    (hs : ∀ i, t < s i) (h₀ : 0 < todaCentralNodePrefactor s)
    (hq : 3 ≤ q) (hp : p ≤ q+1) (hB : 0 ≤ B) (huB : ∀ i, s i-t ≤ B)
    (hBq : B ≤ ((q:ℝ)-1)/2)
    (hcut : B ≤ (((2*q)-2 : ℕ):ℝ)/4*Real.exp (-2)) :
    let n := 2*q-p-1
    let F := todaCentralNodeDensity s n
    0 < F t ∧ -deriv (deriv (fun x => Real.log (F x))) t ≤
      (n:ℝ)*(∑ i : Fin p, (s i-t)^(-2:ℤ))+192 := by
  intro n F
  let u (i : Fin p) := s i-t
  let G := todaShiftedGammaWeight u n (todaCentralNodePrefactor s)
  let g := fun h => Real.log (G h)
  have E (x : ℝ) : F x=G (t-x) := by
    unfold F G todaCentralNodeDensity todaShiftedGammaWeight u
    simp only [add_zero]
    have H (i : Fin p) : s i-t+(t-x)=s i-x := by ring
    simp only [H]
  obtain ⟨hG,H⟩ := todaShiftedGammaWeight_log_curvature u _ h₀ hq hp hB
    (fun i => sub_pos.mpr (hs i)) huB hBq hcut
  have L : (fun x => Real.log (F x)) = (fun x => g (t-x)) := by
    funext x
    unfold g
    rw [E]
  have D : deriv (fun x => g (t-x)) = (fun x => -deriv g (t-x)) := by
    funext x
    exact deriv_comp_const_sub g t x
  constructor
  · simpa only [E,sub_self] using hG
  · rw [L,D]
    change -(deriv (-(fun x : ℝ => deriv g (t-x))) t) ≤ _
    rw [deriv.neg,deriv_comp_const_sub (deriv g) t t,neg_neg,sub_self]
    exact H

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.todaCentralNodeDensity_eq_nested
#print axioms Nuttall.LimitTwo.todaCentralNodeDensity_log_curvature
