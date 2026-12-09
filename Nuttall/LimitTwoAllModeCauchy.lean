import Nuttall.PhiOscillationSeries
import Nuttall.PhiOscillationContourBound
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Fixed inner circle bound for the absolute sum of all theta modes,
including the near modes and derivative order h=0. -/

namespace Nuttall.LimitTwo

open Complex

/-- The same Cauchy radius works for every derivative order and
every real base point in the compact interval. No saddle estimate
or logarithmic restriction on the mode parameter is used. -/
theorem exists_all_theta_derivative_abs_tsum_le {t₀ t₁ ρ : ℝ} (ht : t₀ ≤ t₁)
    (hρ : 0 < ρ) (hR : ρ < Real.pi/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) {t : ℝ}, t₀ ≤ t → t ≤ t₁ →
      Summable (fun j => |iteratedDeriv h (W5.phiSummand j) t|) ∧
      (∑' j, |iteratedDeriv h (W5.phiSummand j) t|) ≤
        C*(h.factorial:ℝ)*(4/ρ)^h := by
  let lo := Real.pi*Real.exp (4*t₀)
  let hi := Real.pi*Real.exp (4*t₁)
  let d := lo*(Real.exp (-ρ)*Real.cos ρ)
  let A := 2*hi^2*Real.exp (9*ρ/4)+3*hi*Real.exp (5*ρ/4)
  let g (j : ℕ) := A*((j:ℝ)^4+(j:ℝ)^2)*Real.exp (-d*(j:ℝ))
  have hd : 0 < d := by
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hR⟩
    unfold d lo
    positivity
  have hA : 0 ≤ A := by unfold A hi; positivity
  have hgn (j : ℕ) : 0 ≤ g j := by unfold g; positivity
  have hs : Summable g := by
    have h4 := Real.summable_pow_mul_exp_neg_nat_mul 4 hd
    have h2 := Real.summable_pow_mul_exp_neg_nat_mul 2 hd
    simpa only [g, add_mul, mul_add, mul_assoc] using (h4.add h2).mul_left A
  refine ⟨Real.exp t₁*(1+∑' j, g j), by
    have H : 0 ≤ ∑' j, g j := tsum_nonneg hgn
    exact mul_pos (Real.exp_pos _) (by linarith only [H]), ?_⟩
  intro h t ht0 ht1
  let X (j : ℕ) := Real.pi*Real.exp (4*t)*(j:ℝ)^2
  let F := Real.exp t₁*(h.factorial:ℝ)*(4/ρ)^h
  have hF : 0 ≤ F := by unfold F; positivity
  have hlow (j : ℕ) : lo*(j:ℝ)^2 ≤ X j := by
    unfold lo X
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) Real.pi_pos.le) (by positivity)
  have hhigh (j : ℕ) : X j ≤ hi*(j:ℝ)^2 := by
    unfold hi X
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) Real.pi_pos.le) (by positivity)
  have hX (j : ℕ) : phiComplexCoordinate j (t:ℂ) = (X j:ℂ) := by
    simp only [phiComplexCoordinate, X, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_exp, Complex.ofReal_ofNat]
    ring
  have hCoeff (j : ℕ) : ‖phiOscillationCoefficient h (X j:ℂ)‖ ≤ g j/ρ^h := by
    have hX0 : 0 ≤ X j := by unfold X; positivity
    have hP : 2*(X j)^2*Real.exp (9*ρ/4)+3*(X j)*Real.exp (5*ρ/4) ≤
        A*((j:ℝ)^4+(j:ℝ)^2) := by
      have H := pow_le_pow_left₀ hX0 (hhigh j) 2
      let u := 2*hi^2*Real.exp (9*ρ/4)
      let v := 3*hi*Real.exp (5*ρ/4)
      have hu : 0 ≤ u := by unfold u; positivity
      have hv : 0 ≤ v := by unfold v hi; positivity
      calc
        _ ≤ 2*(hi*(j:ℝ)^2)^2*Real.exp (9*ρ/4)+
            3*(hi*(j:ℝ)^2)*Real.exp (5*ρ/4) := by gcongr; exact hhigh j
        _ = u*(j:ℝ)^4+v*(j:ℝ)^2 := by unfold u v; ring
        _ ≤ _ := by unfold A; change _ ≤ (u+v)*((j:ℝ)^4+(j:ℝ)^2)
                    nlinarith only [mul_nonneg hu (sq_nonneg (j:ℝ)),
                      mul_nonneg hv (pow_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ)) 4)]
    have hExp : Real.exp (-(X j*(Real.exp (-ρ)*Real.cos ρ))) ≤ Real.exp (-d*(j:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hj : (j:ℝ) ≤ (j:ℝ)^2 := by
        by_cases h : j = 0
        · simp [h]
        have H : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right H (Nat.cast_nonneg j)
      have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hR⟩
      have H := mul_le_mul_of_nonneg_right (hlow j) (show 0 ≤ Real.exp (-ρ)*Real.cos ρ by positivity)
      have HH := mul_le_mul_of_nonneg_left hj hd.le
      unfold d at *
      nlinarith only [H,HH]
    exact (norm_phiOscillationCoefficient_le_inner_circle h hX0 hρ hR.le).trans <|
      div_le_div_of_nonneg_right (mul_le_mul hP hExp (by positivity) (by positivity)) (by positivity)
  have hDom (j : ℕ) : |iteratedDeriv h (W5.phiSummand j) t| ≤ F*g j := by
    rw [iteratedDeriv_phiSummand_eq_oscillationCoefficient, hX, abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ((4:ℝ)^h*(h.factorial:ℝ)*Real.exp t) * (g j/ρ^h) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hCoeff j)) (by positivity)
      _ ≤ ((4:ℝ)^h*(h.factorial:ℝ)*Real.exp t₁) * (g j/ρ^h) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht1) (by positivity))
          (div_nonneg (hgn _) (by positivity))
      _ = _ := by unfold F; rw [div_pow]; ring
  have hS := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hDom (hs.mul_left F)
  refine ⟨hS,(hS.tsum_le_tsum hDom (hs.mul_left F)).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ F*(1+∑' j, g j) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hF
    _ = _ := by unfold F; ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exists_all_theta_derivative_abs_tsum_le
