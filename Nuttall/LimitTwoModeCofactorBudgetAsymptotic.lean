import Nuttall.LimitTwoModeCofactorBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A rank-uniform spatial cutoff for the *single-mode* cofactor budget.
This does not use or provide a cutoff for the comparison with full theta. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped Topology BigOperators

private theorem cofactor_log_le (x : ℝ) (hx : 0 < x) : Real.log x ≤ x :=
  (Real.log_le_sub_one_of_pos hx).trans (sub_le_self _ zero_le_one)

private theorem cofactor_log_factorial_le (k : ℕ) :
    Real.log (k.factorial : ℝ) ≤ (k:ℝ)^2 := by
  by_cases hk : k = 0
  · subst k
    simp
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  calc
    _ ≤ Real.log ((k:ℝ)^k) := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.factorial_le_pow k)
    _ = (k:ℝ)*Real.log k := Real.log_pow _ _
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (cofactor_log_le k hk₀) hk₀.le

private theorem cofactor_log_base_lower {P n Q : ℕ} (hP : 0 < P) (hPQ : P ≤ Q) (hnQ : n ≤ Q) :
    -(27:ℝ)*(Q:ℝ)^3 ≤ Real.log (modeCofactorBaseScale P n) := by
  have hQ : 1 ≤ (Q:ℝ) := by exact_mod_cast hP.trans_le hPQ
  have hQ₀ : 0 ≤ (Q:ℝ) := by positivity
  have hlog (k : ℕ) (hk : k ≤ 3*Q) : Real.log (k.factorial : ℝ) ≤ 9*(Q:ℝ)^2 := by
    refine (cofactor_log_factorial_le k).trans ?_
    have hk' : (k : ℝ) ≤ 3*(Q:ℝ) := by exact_mod_cast hk
    simpa only [mul_pow, show (3:ℝ)^2 = 9 by norm_num] using pow_le_pow_left₀ (by positivity) hk' 2
  have hnon : 0 ≤ Real.log (n.factorial:ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
  have he : Real.log (modeCofactorBaseScale P n) =
      -(∑ i : Fin (P+1), Real.log ((n+i.val).factorial : ℝ)) +
        Real.log (n.factorial : ℝ) - Real.log ((n+(P+1)).factorial : ℝ) := by
    unfold modeCofactorBaseScale
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_prod (fun _ _ => by positivity)]
    simp only [Real.log_inv, Finset.sum_neg_distrib]
  have hsum : (∑ i : Fin (P+1), Real.log ((n+i.val).factorial : ℝ)) ≤
      ((P:ℝ)+1)*(9*(Q:ℝ)^2) := by
    calc
      _ ≤ ∑ _i : Fin (P+1), (9*(Q:ℝ)^2) := by
        apply Finset.sum_le_sum
        intro i _
        exact hlog _ (by have hi := i.isLt; omega)
      _ = _ := by simp
  have hl := hlog (n+(P+1)) (by omega)
  have hP' : (P:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hPQ
  have hm : ((P:ℝ)+2)*(9*(Q:ℝ)^2) ≤ 27*(Q:ℝ)^3 := by
    calc
      _ ≤ (3*(Q:ℝ))*(9*(Q:ℝ)^2) := by gcongr; linarith
      _ = _ := by ring
  rw [he]
  linarith

/-- Uniform log budget at B=log Q. The negative quartic term from the
exterior overwhelms all losses bounded here by a cubic, for X bounded. -/
theorem modeCofactorRelativeTailBudget_log_le {P n Q : ℕ}
    (hP : 0 < P) (hPQ : P ≤ Q) (hnQ : n ≤ Q) {X M : ℝ} (hX : 1 ≤ X) (hXM : X ≤ M) :
    Real.log (modeCofactorRelativeTailBudget P n X (Real.log Q)) ≤
      (120+M*Real.exp 8)*(Q:ℝ)^3 - (3/4)*(Q:ℝ)^4 := by
  let R : ℝ := Q
  let D := modeCofactorTailDegree P n
  let U := Real.exp (D*Real.log (1+D)/4-X/2)/(2*X)
  let J := Real.exp (-(3/4)*(X*Real.exp (4*Real.log R)))/(3*(X*Real.exp (4*Real.log R)))
  let L := modeCofactorBaseScale P n * (Real.exp (-6-(P:ℝ)*X*Real.exp 8) *
    (1 / (2*(P:ℝ)))^(P*P) / 2)
  have hS := modeCofactorBaseScale_pos P n
  have hQ : 1 ≤ R := by unfold R; exact_mod_cast hP.trans_le hPQ
  have hR : 0 < R := by linarith
  have hP' : 0 < (P:ℝ) := by exact_mod_cast hP
  have hP₁ : 1 ≤ (P:ℝ) := by exact_mod_cast hP
  have hPQ' : (P:ℝ) ≤ R := by unfold R; exact_mod_cast hPQ
  have hX' : 0 < X := by linarith
  have hM : 0 ≤ M := by linarith
  have hU : 0 < U := by unfold U; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hL : 0 < L := by unfold L; positivity
  have hD : 0 ≤ D := by unfold D modeCofactorTailDegree; positivity
  have hnQ' : (n:ℝ) ≤ R := by unfold R; exact_mod_cast hnQ
  have hDq : D ≤ 16*R := by unfold D modeCofactorTailDegree; push_cast; linarith
  have hlogU : Real.log U ≤ 64*R^2 := by
    unfold U
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp]
    have hlogD : Real.log (1+D) ≤ D := by
      have hh := Real.log_le_sub_one_of_pos (show 0 < 1+D by linarith)
      linarith
    have H := mul_le_mul_of_nonneg_left hlogD hD
    have hDsq := pow_le_pow_left₀ hD hDq 2
    have hlogpos : 0 ≤ Real.log (2*X) := Real.log_nonneg (by linarith)
    nlinarith
  have h4 : Real.exp (4*Real.log R) = R^4 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by rfl, Real.exp_nat_mul, Real.exp_log hR]
  have hlogJ : Real.log J ≤ -(3/4)*R^4 := by
    unfold J
    rw [h4, Real.log_div (by positivity) (by positivity), Real.log_exp]
    have hpow : 1 ≤ R^4 := one_le_pow₀ hQ
    have hprod : 1 ≤ X*R^4 := one_le_mul_of_one_le_of_one_le hX hpow
    have hl : 0 ≤ Real.log (3*(X*R^4)) := Real.log_nonneg (by linarith)
    have hm := mul_le_mul_of_nonneg_right hX (pow_nonneg hR.le 4)
    linarith
  have hlogL : -(37+M*Real.exp 8)*R^3 ≤ Real.log L := by
    unfold L
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, one_div, Real.log_inv]
    have hSlog := cofactor_log_base_lower hP hPQ hnQ
    change -(27:ℝ)*R^3 ≤ _ at hSlog
    have h2 := cofactor_log_le 2 (by norm_num)
    have hPlog := cofactor_log_le (2*(P:ℝ)) (by positivity)
    have hPsq : (P:ℝ)^2 ≤ R^2 := pow_le_pow_left₀ hP'.le hPQ' 2
    have hPcube : (P:ℝ)^3 ≤ R^3 := pow_le_pow_left₀ hP'.le hPQ' 3
    have hR3 : R^2 ≤ R^3 := by
      rw [pow_succ R 2]
      nlinarith [mul_le_mul_of_nonneg_left hQ (pow_nonneg hR.le 2)]
    have h1 : 1 ≤ R^3 := one_le_pow₀ hQ
    have hRP : (P:ℝ) ≤ R^3 := hPQ'.trans (((by
      nlinarith [mul_le_mul_of_nonneg_left hQ hR.le]) : R ≤ R^2).trans hR3)
    have hXL : X*Real.exp 8*(P:ℝ) ≤ M*Real.exp 8*R^3 := by gcongr
    have hPL := mul_le_mul_of_nonneg_left hPlog (pow_nonneg hP'.le 2)
    push_cast
    nlinarith
  have hlogP : Real.log (P:ℝ) ≤ R := (cofactor_log_le _ hP').trans hPQ'
  have hlogF : Real.log (P.factorial:ℝ) ≤ R^2 :=
    (cofactor_log_factorial_le P).trans (pow_le_pow_left₀ hP'.le hPQ' 2)
  have hPsub₀ : 0 ≤ ((P-1:ℕ):ℝ) := by positivity
  have hPsub : ((P-1:ℕ):ℝ) ≤ R := by unfold R; exact_mod_cast (show P-1 ≤ Q by omega)
  have hUp := mul_le_mul_of_nonneg_left hlogU hPsub₀
  have hUpp := mul_le_mul_of_nonneg_right hPsub (show 0 ≤ 64*R^2 by positivity)
  have hR₂ : R ≤ R^2 := by nlinarith [mul_le_mul_of_nonneg_left hQ hR.le]
  have hR₃ : R^2 ≤ R^3 := by
    rw [pow_succ R 2]
    nlinarith [mul_le_mul_of_nonneg_left hQ (pow_nonneg hR.le 2)]
  change Real.log ((P.factorial:ℝ)*(P:ℝ)*J*U^(P-1)/L) ≤
    (120+M*Real.exp 8)*R^3 - (3/4)*R^4
  rw [Real.log_div (by positivity) hL.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hJ.ne', Real.log_mul (by positivity) hP'.ne', Real.log_pow]
  nlinarith

theorem modeCofactorRelativeTailBudget_pos {P n : ℕ} (hP : 0 < P) {X B : ℝ} (hX : 0 < X) :
    0 < modeCofactorRelativeTailBudget P n X B := by
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  have hs := modeCofactorBaseScale_pos P n
  unfold modeCofactorRelativeTailBudget
  dsimp only
  positivity

theorem modeCofactorRelativeTailBudget_logCut_le_half {P n Q : ℕ}
    (hP : 0 < P) (hPQ : P ≤ Q) (hnQ : n ≤ Q) (hq : 2 ≤ Q) {X M : ℝ}
    (hX : 1 ≤ X) (hXM : X ≤ M) (hlarge : 2*(120+M*Real.exp 8) ≤ (Q:ℝ)) :
    modeCofactorRelativeTailBudget P n X (Real.log Q) ≤ 1/2 := by
  have H := modeCofactorRelativeTailBudget_log_le hP hPQ hnQ hX hXM
  have hp := modeCofactorRelativeTailBudget_pos (n := n) (B := Real.log Q) hP (by linarith : 0 < X)
  apply (Real.log_le_log_iff hp (by norm_num : (0:ℝ) < 1/2)).mp
  have hq' : 2 ≤ (Q:ℝ) := by exact_mod_cast hq
  have hPow₃ : 0 ≤ (Q:ℝ)^3 := by positivity
  have hPow₄ : 16 ≤ (Q:ℝ)^4 := by
    have HH := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq' 4
    norm_num at HH
    exact HH
  have hH := mul_le_mul_of_nonneg_right (show 120+M*Real.exp 8 ≤ (Q:ℝ)/2 by linarith) hPow₃
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [one_div, Real.log_inv]
  nlinarith

/-- Sufficient large-rank conditions for the same independent log cutoff
in both cofactor families and the extra fixed-deficit block for
the Geronimus model determinant, uniform for X∈[1,M]. -/
theorem modeCofactorBudgetHyp_logCut_of_thresholds_fixedDeficit {P n Q : ℕ} (hq : 8 ≤ Q)
    (hPl : Q-1 ≤ P) (hPQ : P ≤ Q) (hnl : Q-4 ≤ n) (hnQ : n ≤ Q)
    {X M : ℝ} (hX : 1 ≤ X) (hXM : X ≤ M)
    (hqM4 : M*Real.exp 4 ≤ (Q:ℝ)) (hqM8 : 8*M ≤ (Q:ℝ)) (hqMM : M^2 ≤ (Q:ℝ))
    (hlarge : 2*(120+M*Real.exp 8) ≤ (Q:ℝ)) (hlog : 2 ≤ Real.log Q)
    (hloc : Real.log Q ≤ (Q:ℝ)/12)
    (hcut : Real.log Q ≤ ((Q:ℝ)/4)*Real.exp (-2)) :
    ModeCofactorBudgetHyp P n Q X (Real.log Q) ∧
      modeCofactorRelativeTailBudget P n X (Real.log Q) ≤ 1/2 := by
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ8 : 8 ≤ (Q:ℝ) := by exact_mod_cast hq
  have hX' : 0 < X := by linarith
  have hε := modeCofactorRelativeTailBudget_logCut_le_half
    (by omega : 0 < P) hPQ hnQ (by omega : 2 ≤ Q) hX hXM hlarge
  refine ⟨{
    nodes_pos := by omega
    level_pos := by omega
    rank := by omega
    X_ge := hX
    q_gt := by linarith
    scale4 := (mul_le_mul_of_nonneg_right hXM (Real.exp_pos _).le).trans hqM4
    scale8 := (mul_le_mul_of_nonneg_left hXM (by norm_num)).trans hqM8
    scaleXX := (pow_le_pow_left₀ hX'.le hXM 2).trans hqMM
    level_ge := ?_
    B_ge := hlog
    B_loc := ?_
    B_cut := ?_
    B_half := ?_
    B_start := ?_
    tail_lt := hε.trans_lt (by norm_num) }, hε⟩
  · have H : (Q:ℝ) ≤ ((2*(n+1):ℕ):ℝ) := by exact_mod_cast (show Q ≤ 2*(n+1) by omega)
    push_cast at H ⊢
    linarith
  · have hh : (Q:ℝ)/X ≤ Q := by
      apply (div_le_iff₀ hX').2
      nlinarith
    have H := Real.log_le_log (div_pos hQ hX') hh
    linarith
  · refine hcut.trans ?_
    have H : (Q:ℝ) ≤ ((n+P+1:ℕ):ℝ) := by exact_mod_cast (show Q ≤ n+P+1 by omega)
    gcongr
  · have H : (Q:ℝ) ≤ ((2*(n+2):ℕ):ℝ) := by exact_mod_cast (show Q ≤ 2*(n+2) by omega)
    push_cast at H
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  · have hD₀ : 0 ≤ modeCofactorTailDegree P n := by unfold modeCofactorTailDegree; positivity
    have hD : modeCofactorTailDegree P n ≤ 16*(Q:ℝ) := by
      have ha : (P:ℝ) ≤ Q := by exact_mod_cast hPQ
      have hb : (n:ℝ) ≤ Q := by exact_mod_cast hnQ
      unfold modeCofactorTailDegree
      push_cast
      linarith
    have h4 : Real.exp (4*Real.log Q) = (Q:ℝ)^4 := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by rfl, Real.exp_nat_mul, Real.exp_log hQ]
    rw [h4]
    calc
      _ ≤ 4*(16*(Q:ℝ))*(Q:ℝ) := by gcongr; linarith
      _ ≤ (Q:ℝ)^4 := by
        have hsq : (64:ℝ) ≤ (Q:ℝ)^2 := by
          have HH := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hQ8 2
          norm_num at HH
          exact HH
        nlinarith [mul_le_mul_of_nonneg_right hsq (pow_nonneg hQ.le 2)]
      _ ≤ X*(Q:ℝ)^4 := by nlinarith [mul_le_mul_of_nonneg_right hX (pow_nonneg hQ.le 4)]

/-- Sufficient large-rank conditions for the same independent log cutoff
in both cofactor families and the extra fixed-deficit block for
the Geronimus model determinant, uniform for X∈[1,M]. -/
theorem modeCofactorBudgetHyp_logCut_of_thresholds {P n Q : ℕ} (hq : 8 ≤ Q)
    (hPl : Q-1 ≤ P) (hPQ : P ≤ Q) (hnl : Q-3 ≤ n) (hnQ : n ≤ Q)
    {X M : ℝ} (hX : 1 ≤ X) (hXM : X ≤ M)
    (hqM4 : M*Real.exp 4 ≤ (Q:ℝ)) (hqM8 : 8*M ≤ (Q:ℝ)) (hqMM : M^2 ≤ (Q:ℝ))
    (hlarge : 2*(120+M*Real.exp 8) ≤ (Q:ℝ)) (hlog : 2 ≤ Real.log Q)
    (hloc : Real.log Q ≤ (Q:ℝ)/12)
    (hcut : Real.log Q ≤ ((Q:ℝ)/4)*Real.exp (-2)) :
    ModeCofactorBudgetHyp P n Q X (Real.log Q) ∧
      modeCofactorRelativeTailBudget P n X (Real.log Q) ≤ 1/2 := by
  exact modeCofactorBudgetHyp_logCut_of_thresholds_fixedDeficit hq hPl hPQ
    (by omega) hnQ hX hXM hqM4 hqM8 hqMM hlarge hlog hloc hcut

private theorem cofactor_eventually_log_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ Q : ℕ in atTop, Real.log Q ≤ c*(Q:ℝ) := by
  have H := Real.isLittleO_log_id_atTop.def hc
  have hT : Tendsto (fun Q : ℕ => (Q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have H' := hT.eventually H
  filter_upwards [H'] with Q hQ
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (Q:ℝ) from Nat.cast_nonneg Q)] at hQ
  exact (le_abs_self _).trans hQ

/-- All finite first-model budget hypotheses, with a half-size exterior
error or better, hold eventually uniformly on any bounded X interval. -/
theorem modeCofactorBudgetHyp_eventually_logCut_fixedDeficit (M : ℝ) :
    ∀ᶠ Q : ℕ in atTop, ∀ P n : ℕ, Q-1 ≤ P → P ≤ Q → Q-4 ≤ n → n ≤ Q →
      ∀ X : ℝ, 1 ≤ X → X ≤ M →
        ModeCofactorBudgetHyp P n Q X (Real.log Q) ∧
          modeCofactorRelativeTailBudget P n X (Real.log Q) ≤ 1/2 := by
  have hR : Tendsto (fun Q : ℕ => (Q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun Q : ℕ => Real.log Q) atTop atTop := Real.tendsto_log_atTop.comp hR
  filter_upwards [eventually_ge_atTop (8:ℕ), hR.eventually_ge_atTop (M*Real.exp 4),
    hR.eventually_ge_atTop (8*M), hR.eventually_ge_atTop (M^2),
    hR.eventually_ge_atTop (2*(120+M*Real.exp 8)), hL.eventually_ge_atTop 2,
    cofactor_eventually_log_le (1/12) (by norm_num),
    cofactor_eventually_log_le (Real.exp (-2)/4) (by positivity)] with Q hq hM4 hM8 hMM hlarge hlog hloc hcut
  intro P n hPl hPQ hnl hnQ X hX hXM
  exact modeCofactorBudgetHyp_logCut_of_thresholds_fixedDeficit hq hPl hPQ hnl hnQ hX hXM hM4 hM8 hMM
    hlarge hlog (by linarith) (by
      refine hcut.trans_eq ?_
      ring)

/-- All finite first-model budget hypotheses, with a half-size exterior
error or better, hold eventually uniformly on any bounded X interval. -/
theorem modeCofactorBudgetHyp_eventually_logCut (M : ℝ) :
    ∀ᶠ Q : ℕ in atTop, ∀ P n : ℕ, Q-1 ≤ P → P ≤ Q → Q-3 ≤ n → n ≤ Q →
      ∀ X : ℝ, 1 ≤ X → X ≤ M →
        ModeCofactorBudgetHyp P n Q X (Real.log Q) ∧
          modeCofactorRelativeTailBudget P n X (Real.log Q) ≤ 1/2 := by
  exact (modeCofactorBudgetHyp_eventually_logCut_fixedDeficit M).mono
    (fun _ H P n hPl hPQ hnl hnQ => H P n hPl hPQ (by omega) hnQ)

private noncomputable def cofactorInvConst : ℝ :=
  4 / ((Real.exp (-(1+2*(12-Real.log (4/15))))/3)/8)

private theorem cofactorInvConst_pos : 0 < cofactorInvConst := by
  unfold cofactorInvConst
  positivity

private theorem cofactorInverseMoment_real {Q : ℝ} (hQ : 1 < Q) :
    (inverseMomentBound 1 Q).toReal = cofactorInvConst / Real.log Q := by
  have hlog := Real.log_pos hQ
  unfold inverseMomentBound cofactorInvConst
  rw [pow_one, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- A fixed coefficient scale for the single-mode bounds in (5.1)–(5.2). -/
noncomputable def modeCofactorShapeConst : ℝ := max 1 (2*cofactorInvConst)

private theorem modeCofactorShapeConst_pos : 0 < modeCofactorShapeConst :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The finite compact/exterior budget has the desired
polynomial prefactor and factorial decay, with both constants explicit. -/
theorem modeCofactorFiniteBudget_le_shape {P n Q j : ℕ} (hQ : 3 ≤ Q) (hPQ : P ≤ Q)
    (hnl : Q-2 ≤ n) (hnQ : n ≤ Q) (hj : j ≤ P) {ε : ℝ} (hε : ε ≤ 1/2) :
    (modeCofactorCubeRealBudget P n (inverseMomentBound 1 (Q:ℝ)).toReal j + ε)/(1-ε) ≤
      42*(Q:ℝ) * (modeCofactorShapeConst*(Q:ℝ)^2/Real.log Q)^j / (j.factorial:ℝ) := by
  let R : ℝ := Q
  let κ := (inverseMomentBound 1 R).toReal
  let U : ℝ := ((n+P:ℕ):ℝ)
  let α : ℝ := 3/(n+1 : ℝ)
  let K : ℝ := max (P:ℝ) ((P:ℝ)*U*κ)
  let S := modeCofactorShapeConst*R^2/Real.log R
  let H := modeCofactorCubeRealBudget P n κ j
  have hR : 1 < R := by unfold R; exact_mod_cast (show 1 < Q by omega)
  have hR₀ : 0 ≤ R := by linarith
  have hlog := Real.log_pos hR
  have hκ : 0 ≤ κ := ENNReal.toReal_nonneg
  have hU : 0 ≤ U := by unfold U; positivity
  have hα : 0 ≤ α := by unfold α; positivity
  have hP' : (P:ℝ) ≤ R := by unfold R; exact_mod_cast hPQ
  have hn' : (n:ℝ) ≤ R := by unfold R; exact_mod_cast hnQ
  have hJ' : (j:ℝ) ≤ R := (by exact_mod_cast hj : (j:ℝ) ≤ P) |>.trans hP'
  have hnU : U ≤ 2*R := by unfold U; push_cast; linarith
  have hnL : R ≤ 2*((n:ℝ)+1) := by
    unfold R
    exact_mod_cast (show Q ≤ 2*(n+1) by omega)
  have hαU : α*U ≤ 12 := by
    unfold α
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hS : 0 ≤ S := by unfold S; have hh := modeCofactorShapeConst_pos; positivity
  have hK : 0 ≤ K := (Nat.cast_nonneg P).trans (le_max_left _ _)
  have hKS : K ≤ S := by
    refine max_le ?_ ?_
    · apply hP'.trans
      apply (le_div_iff₀ hlog).2
      have hh := mul_le_mul_of_nonneg_left (cofactor_log_le R (by linarith)) hR₀
      have hc := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ modeCofactorShapeConst from
        le_max_left _ _) (pow_nonneg hR₀ 2)
      nlinarith
    · unfold S κ
      rw [cofactorInverseMoment_real hR, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hlog.le
      have hh :=
        mul_le_mul_of_nonneg_right (mul_le_mul hP' hnU hU hR₀) cofactorInvConst_pos.le
      have hc := mul_le_mul_of_nonneg_right (show 2*cofactorInvConst ≤ modeCofactorShapeConst from
        le_max_right _ _) (pow_nonneg hR₀ 2)
      nlinarith
  have hfac : 0 < (j.factorial : ℝ) := by positivity
  have hH₁ : 1 ≤ H := by
    unfold H modeCofactorCubeRealBudget
    exact le_add_of_nonneg_right (by positivity)
  have hH : H ≤ (1+(1+α*U)*(j:ℝ))*K^j/(j.factorial:ℝ) :=
    modeCofactorCubeRealBudget_le_expTerm P n j hj hκ
  have hlinear : 1+(1+α*U)*(j:ℝ) ≤ 14*R := by
    have hh := mul_le_mul_of_nonneg_right (show 1+α*U ≤ 13 by linarith) (Nat.cast_nonneg j)
    linarith
  have hfacShape : H ≤ 14*R*S^j/(j.factorial:ℝ) := by
    refine hH.trans (div_le_div_of_nonneg_right ?_ hfac.le)
    exact mul_le_mul hlinear (pow_le_pow_left₀ hK hKS _) (pow_nonneg hK _) (by positivity)
  have hbase : 0 < 1-ε := by linarith
  change (H+ε)/(1-ε) ≤ 42*R*S^j/(j.factorial:ℝ)
  calc
    _ ≤ 3*H := by
      apply (div_le_iff₀ hbase).2
      nlinarith [mul_le_mul_of_nonneg_right hε (show 0 ≤ H by linarith)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hfacShape (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

private theorem cofactorModelX_mem {T t : ℝ} (ht : t ∈ Icc 0 T) :
    1 ≤ Real.pi*Real.exp (4*t) ∧ Real.pi*Real.exp (4*t) ≤ Real.pi*Real.exp (4*T) := by
  have hx : 1 ≤ Real.exp (4*t) := Real.one_le_exp_iff.mpr (by linarith [ht.1])
  exact ⟨one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hx,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) Real.pi_pos.le⟩

/-- The magnitudes in §5 hold uniformly for t in a fixed compact subset
of the positive half-axis. Neither the full-theta transfer nor the signs
of every numerator cofactor are implicit in this statement. -/
theorem firstMode_matrix_bounds_eventually_compact (T : ℝ) :
    ∀ᶠ Q : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      (∀ j : Fin ((Q-1)+1),
        (shiftedMomentMatrix (firstModeMoment t) ((Q-1)+1)).det ≠ 0 →
        |firstInverseColumn (firstModeMoment t) ((Q-1)+1) j /
          firstInverseColumn (firstModeMoment t) ((Q-1)+1) 0| ≤
          42*(Q:ℝ) * (modeCofactorShapeConst*(Q:ℝ)^2/Real.log Q)^j.val / (j.val.factorial:ℝ)) ∧
      (∀ j : Fin Q, (shiftedMomentMatrix (firstModeMoment t) Q).det ≠ 0 →
        |borderVector (firstModeMoment t) Q j| ≤
          42*(Q:ℝ) * (modeCofactorShapeConst*(Q:ℝ)^2/Real.log Q)^(j.val+1) /
            ((j.val+1).factorial:ℝ)) := by
  filter_upwards [eventually_ge_atTop (3:ℕ),
    modeCofactorBudgetHyp_eventually_logCut (Real.pi*Real.exp (4*T))] with Q hQ H
  intro t ht
  obtain ⟨hX, hXT⟩ := cofactorModelX_mem ht
  obtain ⟨hC, hCε⟩ := H (Q-1) (Q-1) (by omega) (by omega) (by omega) (by omega) _ hX hXT
  obtain ⟨hD, hDε⟩ := H Q (Q-2) (by omega) (by omega) (by omega) (by omega) _ hX hXT
  constructor
  · intro j hd
    exact (firstModeFirstInverseColumn_ratio_le_finiteBudget (by omega) ht.1 j hd hC).trans
      (modeCofactorFiniteBudget_le_shape hQ (by omega) (by omega) (by omega)
        (by have hj := j.isLt; omega) hCε)
  · intro j hd
    exact (firstModeBorderVector_le_finiteBudget (by omega) ht.1 j hd hD).trans
      (modeCofactorFiniteBudget_le_shape hQ (by omega) (by omega) (by omega)
        (by have hj := j.isLt; omega) hDε)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.modeCofactorRelativeTailBudget_log_le

#print axioms Nuttall.LimitTwo.modeCofactorBudgetHyp_eventually_logCut

#print axioms Nuttall.LimitTwo.modeCofactorFiniteBudget_le_shape
#print axioms Nuttall.LimitTwo.firstMode_matrix_bounds_eventually_compact
