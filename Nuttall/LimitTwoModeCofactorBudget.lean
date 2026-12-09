import Nuttall.LimitTwoModeCofactorAndreief
import Mathlib.Data.Nat.Choose.Bounds

/-! Finite real budgets for the signed first-model matrix ratios of §5. -/

namespace Nuttall.LimitTwo

open Set MeasureTheory Filter
open scoped ENNReal BigOperators

/-- The compact budget in ordinary real arithmetic. -/
noncomputable def modeCofactorCubeRealBudget (P n : ℕ) (κ : ℝ) (j : ℕ) : ℝ :=
  1 + ∑ l ∈ Finset.range j,
    (((n+l+1).factorial : ℝ) / (n.factorial : ℝ)) *
      ((P.choose (l+1) : ℝ) * κ^(l+1) +
        (3/(n+1 : ℝ)) * ((P.choose l : ℝ) * κ^l))

theorem modeCofactorCubeBudget_eq_ofReal (P n : ℕ) (q : ℝ) (j : ℕ) :
    modeCofactorCubeBudget P n q j =
      ENNReal.ofReal (modeCofactorCubeRealBudget P n (inverseMomentBound 1 q).toReal j) := by
  let κ := (inverseMomentBound 1 q).toReal
  have hκ : 0 ≤ κ := ENNReal.toReal_nonneg
  have hκe : ENNReal.ofReal κ = inverseMomentBound 1 q :=
    ENNReal.ofReal_toReal (by unfold inverseMomentBound; exact ENNReal.ofReal_ne_top)
  have hc : ∀ l ∈ Finset.range j, 0 ≤
      (((n+l+1).factorial : ℝ) / (n.factorial : ℝ)) *
      ((P.choose (l+1) : ℝ) * κ^(l+1) +
        (3/(n+1 : ℝ)) * ((P.choose l : ℝ) * κ^l)) := by intro l _; positivity
  change modeCofactorCubeBudget P n q j = ENNReal.ofReal (modeCofactorCubeRealBudget P n κ j)
  unfold modeCofactorCubeRealBudget modeCofactorCubeBudget
  rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg hc), ENNReal.ofReal_one,
    ENNReal.ofReal_sum_of_nonneg hc]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow hκ, ENNReal.ofReal_pow hκ, hκe]

theorem modeCofactorCompactMass_nonneg {P n : ℕ} (X B : ℝ) (j : Fin (P+1)) :
    0 ≤ modeCofactorCompactMass X B n j :=
  integral_nonneg (modeCofactorDensity_nonneg X n j)

/-- Ordinary integrals version of the compact cofactor bound. -/
theorem modeCofactorCompactMass_le_budget {p n : ℕ} (hn : 0 < n) (hp : p ≤ 2*(n+1))
    {q X B : ℝ} (hX : 1 ≤ X) (hq : 1 < q) (h4 : X*Real.exp 4 ≤ q) (h8 : 8*X ≤ q)
    (hXX : X^2 ≤ q) (ha : q/2 ≤ ((n+1 : ℕ):ℝ)) (hB₀ : 0 ≤ B)
    (hB : 2*(Real.log (q/X)/4)/3 ≤ B)
    (hcut : B ≤ ((n+1+p+1:ℕ):ℝ)/4*Real.exp (-2))
    (hhalf : 3*B/((n:ℝ)+2) ≤ 1/2) (j : Fin (p+2)) :
    modeCofactorCompactMass X B n j ≤
      modeCofactorCubeRealBudget (p+1) n (inverseMomentBound 1 q).toReal j.val *
        modeCofactorCompactMass X B n (0 : Fin (p+2)) := by
  let μ := Measure.pi (fun _ : Fin (p+1) => (volume : Measure ℝ).restrict (Icc 0 B))
  let C := Icc (fun _ : Fin (p+1) => (0:ℝ)) (fun _ => B)
  have hμ : μ = volume.restrict C := by
    unfold μ
    rw [← Measure.restrict_pi_pi (μ := fun _ : Fin (p+1) => (volume : Measure ℝ))]
    congr 1
    ext s
    simp [C, Pi.le_def]
  have hI (k : Fin (p+2)) : Integrable (modeCofactorDensity X n k) μ := by
    have H := (modeCofactorSignedDensity_integrable (n := n) hX k).norm
    simp_rw [Real.norm_eq_abs, abs_modeCofactorSignedDensity] at H
    have H' := H.integrableOn (s := Iic (fun _ : Fin (p+1) => B))
    rw [IntegrableOn, modeCofactor_restrict_cube, ← hμ] at H'
    exact H'
  have hlin (k : Fin (p+2)) :
      (∫⁻ u, ENNReal.ofReal (modeCofactorDensity X n k u) ∂μ) =
        ENNReal.ofReal (modeCofactorCompactMass X B n k) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hI k)
      (Eventually.of_forall (modeCofactorDensity_nonneg X n k)), hμ]
    rfl
  have H := modeCofactorCube_lintegral_le hn hp (by linarith : 0 < X) hq h4 h8 hXX ha
    hB₀ hB hcut hhalf j
  change (∫⁻ u, ENNReal.ofReal (modeCofactorDensity X n j u) ∂μ) ≤
    modeCofactorCubeBudget (p+1) n q j.val *
      (∫⁻ u, ENNReal.ofReal (modeCofactorDensity X n (0 : Fin (p+2)) u) ∂μ) at H
  have hbudget : 0 ≤ modeCofactorCubeRealBudget (p+1) n (inverseMomentBound 1 q).toReal j.val := by
    unfold modeCofactorCubeRealBudget
    positivity
  rw [hlin, hlin, modeCofactorCubeBudget_eq_ofReal, ← ENNReal.ofReal_mul hbudget] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hbudget
    (modeCofactorCompactMass_nonneg _ _ (0 : Fin (p+2))))).mp H

private theorem cofactorFactorialRatio_le_pow (P n k : ℕ) (hk : k ≤ P) :
    ((n+k).factorial : ℝ) / (n.factorial : ℝ) ≤ ((n+P : ℕ) : ℝ)^k := by
  have he : ((n+k).factorial : ℝ) =
      (n.factorial : ℝ) * ((n+1).ascFactorial k : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial n k).symm
  have hfact : 0 < (n.factorial : ℝ) := by positivity
  rw [he, mul_div_cancel_left₀ _ hfact.ne']
  exact_mod_cast (Nat.ascFactorial_le_pow_add n k).trans
    (Nat.pow_le_pow_left (by omega : n+k ≤ n+P) _)

private theorem cofactorExpTerm_mono (P : ℕ) {K : ℝ} (hK : (P : ℝ) ≤ K) :
    MonotoneOn (fun l : ℕ => K^l / (l.factorial : ℝ)) (Set.Iic P) := by
  have hK₀ : 0 ≤ K := (Nat.cast_nonneg P).trans hK
  have H (k : ℕ) (hk : k+1 ≤ P) : K^k / (k.factorial : ℝ) ≤
      K^(k+1) / ((k+1).factorial : ℝ) := by
    have hfac : 0 < (k.factorial : ℝ) := by positivity
    have hsucc : 0 < (k : ℝ)+1 := by positivity
    have hsk : (k : ℝ)+1 ≤ K := by
      apply le_trans _ hK
      exact_mod_cast hk
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    apply (le_div_iff₀ (mul_pos hsucc hfac)).mpr
    calc
      _ = K^k * ((k:ℝ)+1) := by field_simp [hfac.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsk (pow_nonneg hK₀ _)
  have hm : Monotone (fun k : ℕ => K^(min k P) / ((min k P).factorial : ℝ)) := by
    apply monotone_nat_of_le_succ
    intro k
    by_cases h : k < P
    · simpa only [min_eq_left h.le, min_eq_left (Nat.succ_le_iff.mpr h)] using H k h
    · rw [min_eq_right (by omega : P ≤ k), min_eq_right (by omega : P ≤ k+1)]
  intro a ha b hb hab
  exact (by simpa only [min_eq_left (show a ≤ P from ha), min_eq_left (show b ≤ P from hb)]
    using hm hab)

/-- Finite exponential-coefficient majorant for the entire cube budget,
with no asymptotic or kernel-transfer hypothesis. -/
theorem modeCofactorCubeRealBudget_le_expTerm (P n j : ℕ) (hj : j ≤ P)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    let U : ℝ := ((n+P:ℕ):ℝ)
    let α : ℝ := 3/(n+1 : ℝ)
    let K : ℝ := max (P:ℝ) ((P:ℝ)*U*κ)
    modeCofactorCubeRealBudget P n κ j ≤
      (1+(1+α*U)*(j:ℝ)) * K^j / (j.factorial : ℝ) := by
  intro U α K
  let M := (P:ℝ)*U*κ
  let F := fun l : ℕ => (((n+l+1).factorial : ℝ) / (n.factorial : ℝ))
  let E := fun l : ℕ => K^l / (l.factorial : ℝ)
  have hP : (P:ℝ) ≤ K := le_max_left _ _
  have hMK : M ≤ K := le_max_right _ _
  have hα : 0 ≤ α := by unfold α; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hm := cofactorExpTerm_mono P hP
  have hEj (l : ℕ) (hl : l ≤ j) : E l ≤ E j := hm (hl.trans hj) hj hl
  have hE : 1 ≤ E j := by simpa [E] using hEj 0 (Nat.zero_le _)
  have hchoose (l : ℕ) : (P.choose l : ℝ) ≤ (P : ℝ)^l / (l.factorial:ℝ) :=
    Nat.choose_le_pow_div l P
  have hT (l : ℕ) (hl : l ∈ Finset.range j) :
      F l * ((P.choose (l+1) : ℝ)*κ^(l+1) + α*((P.choose l : ℝ)*κ^l)) ≤
      (1+α*U)*E j := by
    have hlJ : l+1 ≤ j := Finset.mem_range.mp hl
    have hF : F l ≤ U^(l+1) := by
      exact cofactorFactorialRatio_le_pow P n (l+1) (hlJ.trans hj)
    have hA (k : ℕ) : U^k * ((P.choose k : ℝ)*κ^k) ≤ E k := by
      calc
        _ ≤ U^k * (((P:ℝ)^k/(k.factorial:ℝ))*κ^k) := by gcongr; exact hchoose _
        _ = M^k / (k.factorial:ℝ) := by unfold M; simp only [mul_pow]; ring
        _ ≤ E k := div_le_div_of_nonneg_right (pow_le_pow_left₀ hM hMK _) (by positivity)
    have hA₁ := (hA (l+1)).trans (hEj _ hlJ)
    have hA₀ := (hA l).trans (hEj _ (Nat.le_of_succ_le hlJ))
    calc
      _ ≤ U^(l+1) * ((P.choose (l+1) : ℝ)*κ^(l+1) + α*((P.choose l : ℝ)*κ^l)) := by gcongr
      _ = U^(l+1) * ((P.choose (l+1) : ℝ)*κ^(l+1)) +
          (α*U)*(U^l*((P.choose l : ℝ)*κ^l)) := by rw [pow_succ U l]; ring
      _ ≤ E j + (α*U)*E j := add_le_add hA₁ (mul_le_mul_of_nonneg_left hA₀ (by positivity))
      _ = _ := by ring
  unfold modeCofactorCubeRealBudget
  change _ ≤ (1+(1+α*U)*(j:ℝ)) * K^j / (j.factorial : ℝ)
  calc
    _ ≤ E j + ∑ _l ∈ Finset.range j, (1+α*U)*E j :=
      add_le_add hE (Finset.sum_le_sum hT)
    _ = _ := by simp [E]; ring

/-- The proved relative exterior budget obtained with the independent
product envelope and the explicit compact reference lower bound. -/
noncomputable def modeCofactorRelativeTailBudget (P n : ℕ) (X B : ℝ) : ℝ :=
  let D := modeCofactorTailDegree P n
  let U := Real.exp (D*Real.log (1+D)/4-X/2)/(2*X)
  let J := Real.exp (-(3/4)*(X*Real.exp (4*B)))/(3*(X*Real.exp (4*B)))
  let L := modeCofactorBaseScale P n * (Real.exp (-6-(P:ℝ)*X*Real.exp 8) *
    (1 / (2*(P:ℝ)))^(P*P) / 2)
  (P.factorial : ℝ) * (P:ℝ) * J * U^(P-1) / L

/-- All finite hypotheses used by the first-model compact/exterior
budget. The spatial cutoff B is not shared with a full-theta comparison. -/
structure ModeCofactorBudgetHyp (P n : ℕ) (q X B : ℝ) : Prop where
  nodes_pos : 0 < P
  level_pos : 0 < n
  rank : P-1 ≤ 2*(n+1)
  X_ge : 1 ≤ X
  q_gt : 1 < q
  scale4 : X*Real.exp 4 ≤ q
  scale8 : 8*X ≤ q
  scaleXX : X^2 ≤ q
  level_ge : q/2 ≤ ((n+1 : ℕ):ℝ)
  B_ge : 2 ≤ B
  B_loc : 2*(Real.log (q/X)/4)/3 ≤ B
  B_cut : B ≤ ((n+P+1:ℕ):ℝ)/4*Real.exp (-2)
  B_half : 3*B/((n:ℝ)+2) ≤ 1/2
  B_start : 4*modeCofactorTailDegree P n*B ≤ X*Real.exp (4*B)
  tail_lt : modeCofactorRelativeTailBudget P n X B < 1

/-- Finite verified composition: the compact coefficient budget is
perturbed by the tail in the numerator and in the signed denominator. -/
theorem modeCofactorIntegral_ratio_le_finiteBudget {P n : ℕ} {q X B : ℝ}
    (h : ModeCofactorBudgetHyp P n q X B) (j : Fin (P+1)) :
    let ε := modeCofactorRelativeTailBudget P n X B
    let H := modeCofactorCubeRealBudget P n (inverseMomentBound 1 q).toReal j.val
    0 < modeCofactorIntegral X n (0 : Fin (P+1)) ∧
      |modeCofactorIntegral X n j / modeCofactorIntegral X n (0 : Fin (P+1))| ≤
        (H+ε)/(1-ε) := by
  intro ε H
  let C := fun k : Fin (P+1) => modeCofactorCompactMass X B n k
  let T := fun k : Fin (P+1) => modeCofactorExteriorMass X B n k
  have hc : C j ≤ H*C 0 := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.nodes_pos.ne'
    have hcut : B ≤ ((n+1+p+1:ℕ):ℝ)/4*Real.exp (-2) := by
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h.B_cut
    exact modeCofactorCompactMass_le_budget h.level_pos (by simpa using h.rank)
      h.X_ge h.q_gt h.scale4 h.scale8 h.scaleXX h.level_ge (by linarith [h.B_ge])
      h.B_loc hcut h.B_half j
  have ht (k : Fin (P+1)) : 0 < C 0 ∧ T k / C 0 ≤ ε := by
    exact modeCofactorDensity_relative_tail_le h.nodes_pos k h.X_ge h.B_ge h.B_cut h.B_start
  have hC := (ht j).1
  have hT (k : Fin (P+1)) : T k ≤ ε*C 0 := (div_le_iff₀ hC).mp (ht k).2
  have hε : 0 < 1-ε := sub_pos.mpr h.tail_lt
  obtain ⟨hI, hI₀⟩ := modeCofactorIntegral_cube_exterior_bounds h.X_ge (by linarith [h.B_ge]) h.B_cut j
  have hden : (1-ε)*C 0 ≤ modeCofactorIntegral X n (0 : Fin (P+1)) := by
    change C 0 - T 0 ≤ _ at hI₀
    linarith [hT 0]
  have hnum : |modeCofactorIntegral X n j| ≤ (H+ε)*C 0 := by
    change _ ≤ C j + T j at hI
    linarith [hT j]
  have hz := mul_pos hε hC
  have hbase := hz.trans_le hden
  refine ⟨hbase, ?_⟩
  rw [abs_div, abs_of_pos hbase]
  calc
    _ ≤ ((H+ε)*C 0)/((1-ε)*C 0) := (div_le_div_of_nonneg_right hnum hbase.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hnum) hz hden)
    _ = _ := by field_simp [hC.ne', hε.ne']

theorem firstModeFirstInverseColumn_ratio_le_finiteBudget {q₀ : ℕ} (hq₀ : 2 ≤ q₀)
    {t q B : ℝ} (ht : 0 ≤ t) (j : Fin ((q₀-1)+1))
    (hdet : (shiftedMomentMatrix (firstModeMoment t) ((q₀-1)+1)).det ≠ 0)
    (h : ModeCofactorBudgetHyp (q₀-1) (q₀-1) q (Real.pi*Real.exp (4*t)) B) :
    let ε := modeCofactorRelativeTailBudget (q₀-1) (q₀-1) (Real.pi*Real.exp (4*t)) B
    let H := modeCofactorCubeRealBudget (q₀-1) (q₀-1) (inverseMomentBound 1 q).toReal j.val
    |firstInverseColumn (firstModeMoment t) ((q₀-1)+1) j /
      firstInverseColumn (firstModeMoment t) ((q₀-1)+1) 0| ≤ (H+ε)/(1-ε) := by
  intro ε H
  obtain ⟨h₀, hR⟩ := modeCofactorIntegral_ratio_le_finiteBudget h j
  rw [firstModeFirstInverseColumn_ratio_eq_signed_integrals (by omega) j ht hdet h₀.ne']
  simpa only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hR

theorem firstModeBorderVector_le_finiteBudget {q₀ : ℕ} (hq₀ : 2 ≤ q₀)
    {t q B : ℝ} (ht : 0 ≤ t) (j : Fin q₀)
    (hdet : (shiftedMomentMatrix (firstModeMoment t) q₀).det ≠ 0)
    (h : ModeCofactorBudgetHyp q₀ (q₀-2) q (Real.pi*Real.exp (4*t)) B) :
    let ε := modeCofactorRelativeTailBudget q₀ (q₀-2) (Real.pi*Real.exp (4*t)) B
    let H := modeCofactorCubeRealBudget q₀ (q₀-2) (inverseMomentBound 1 q).toReal (j.val+1)
    |borderVector (firstModeMoment t) q₀ j| ≤ (H+ε)/(1-ε) := by
  intro ε H
  obtain ⟨_, hR⟩ := modeCofactorIntegral_ratio_le_finiteBudget h j.succ
  rw [firstModeBorderVector_eq_signed_integral_ratio hq₀ j ht hdet]
  dsimp only [H, ε]
  simpa only [Fin.val_succ, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hR

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.modeCofactorCompactMass_le_budget
#print axioms Nuttall.LimitTwo.modeCofactorCubeRealBudget_le_expTerm

#print axioms Nuttall.LimitTwo.modeCofactorIntegral_ratio_le_finiteBudget
#print axioms Nuttall.LimitTwo.firstModeFirstInverseColumn_ratio_le_finiteBudget
#print axioms Nuttall.LimitTwo.firstModeBorderVector_le_finiteBudget
