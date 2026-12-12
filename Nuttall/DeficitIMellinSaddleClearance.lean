import Nuttall.DeficitIPhaseParameters
import Nuttall.DeficitIEndpointChartUniformInput
import Mathlib.Analysis.Complex.Exponential

/-!
# Uniform Mellin and saddle clearance (§§4–5)

The Lambert normalization is the same one as in PhaseParameters.
There is one Mellin half-plane margin for all X in the Manuscript
window. The argument does not assume a > 0 in the compact saddle
box: positivity, its quantitative rate, and the extra space for a
fixed multiple of rho are derived below.
-/

noncomputable section

open Set Metric

namespace Nuttall.DeficitI

/-- Explicit uniform bound for ε = 1/W when X ≤ A₀ q. -/
def mellinEpsilonUpper (A₀ : ℝ) : ℝ :=
  (min 1 (Real.exp (5/4)/(4*A₀*Real.exp 1)))⁻¹

/-- Additive offset in W ≤ log q + L, once log q ≥ 1 and X ≥ π. -/
def mellinLambertLogOffset : ℝ :=
  max 0 (Real.log (Real.exp (5/4)/(4*Real.pi)))

theorem mellinEpsilonUpper_pos {A₀ : ℝ} (hA₀ : 0 < A₀) :
    0 < mellinEpsilonUpper A₀ := by
  unfold mellinEpsilonUpper
  exact inv_pos.mpr (lt_min (by norm_num) (by positivity))

theorem mellinLambertLogOffset_nonneg : 0 ≤ mellinLambertLogOffset :=
  le_max_left _ _

/-- Upper bound for ε on the whole allowed upper X window; no large
q hypothesis is needed. -/
theorem mellinW_inv_le_uniform
    {q : ℕ} {X A₀ : ℝ} (hq : 0 < q) (hX : 0 < X)
    (hA₀ : 0 < A₀) (hXA : X ≤ A₀*(q:ℝ)) :
    0 < (mellinW q X hq hX)⁻¹ ∧
      (mellinW q X hq hX)⁻¹ ≤ mellinEpsilonUpper A₀ := by
  let W := mellinW q X hq hX
  obtain ⟨hW,hWe⟩ := mellinW_spec hq hX
  change 0 < W at hW
  let w₀ := min 1 (Real.exp (5/4)/(4*A₀*Real.exp 1))
  have hw₀ : 0 < w₀ := lt_min (by norm_num) (by positivity)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hw₁ : w₀ ≤ W := by
    by_cases h : 1 ≤ W
    · exact (min_le_left _ _).trans h
    · have hEl := Real.exp_le_exp.mpr (le_of_not_ge h)
      have hep : Real.exp (5/4)/(4*A₀) ≤ W*Real.exp W := by
        rw [hWe]
        have H' := div_le_div_of_nonneg_left
          (by positivity : 0 ≤ Real.exp (5/4)*(q:ℝ)) (by positivity : 0 < 4*X)
          (mul_le_mul_of_nonneg_left hXA (by norm_num : (0:ℝ) ≤ 4))
        convert H' using 1
        field_simp [hq'.ne',hA₀.ne']
      have hE := hep.trans (mul_le_mul_of_nonneg_left hEl hW.le)
      have hlow : Real.exp (5/4)/(4*A₀*Real.exp 1) ≤ W := by
        rw [← div_div]
        exact (div_le_iff₀ (Real.exp_pos 1)).mpr hE
      exact (min_le_right _ _).trans hlow
  exact ⟨inv_pos.mpr hW,inv_anti₀ hw₀ hw₁⟩

theorem mellinW_le_log_add
    {q : ℕ} {X : ℝ} (hq : 0 < q) (hX : 0 < X)
    (hπ : Real.pi ≤ X) (hlog : 1 ≤ Real.log (q:ℝ)) :
    mellinW q X hq hX ≤ Real.log (q:ℝ)+mellinLambertLogOffset := by
  let W := mellinW q X hq hX
  let A := Real.exp (5/4)/(4*Real.pi)
  obtain ⟨hW,hWe⟩ := mellinW_spec hq hX
  change 0 < W at hW
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hA : 0 < A := by unfold A; positivity
  by_cases hw : W ≤ 1
  · exact hw.trans (hlog.trans (le_add_of_nonneg_right mellinLambertLogOffset_nonneg))
  · have H : Real.exp W ≤ A*(q:ℝ) := by
      calc
        _ ≤ W*Real.exp W := by
          simpa using mul_le_mul_of_nonneg_right (le_of_not_ge hw) (Real.exp_pos W).le
        _ = Real.exp (5/4)*(q:ℝ)/(4*X) := hWe
        _ ≤ Real.exp (5/4)*(q:ℝ)/(4*Real.pi) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hπ (by norm_num))
        _ = A*(q:ℝ) := by unfold A; ring
    have H' := Real.log_le_log (Real.exp_pos W) H
    rw [Real.log_exp,Real.log_mul hA.ne' hq'.ne'] at H'
    exact H'.trans (by
      have hO : Real.log A ≤ mellinLambertLogOffset := le_max_right _ _
      linarith)

/-- Uniform lower bound on ε log q for any fixed κ<1, with explicit
threshold in log q. -/
theorem mellinW_inv_mul_log_ge
    {q : ℕ} {X κ : ℝ} (hq : 0 < q) (hX : 0 < X)
    (hπ : Real.pi ≤ X) (hκ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hlog : 1 ≤ Real.log (q:ℝ))
    (hoff : mellinLambertLogOffset/(1-κ) ≤ Real.log (q:ℝ)) :
    κ ≤ (mellinW q X hq hX)⁻¹*Real.log (q:ℝ) := by
  have hW := (mellinW_spec hq hX).1
  have hWup := mellinW_le_log_add hq hX hπ hlog
  have H := (div_le_iff₀ (sub_pos.mpr hκ₁)).mp hoff
  have H' := mul_le_mul_of_nonneg_left hWup hκ
  have H'' := mul_le_mul_of_nonneg_right hκ₁.le mellinLambertLogOffset_nonneg
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hW).mpr
  nlinarith only [H,H',H'']

/-- Uniform eventual lower bound for every fixed κ<1. The finite
threshold is obtained from the same explicit logarithmic offset,
not a new asymptotic premise for the Lambert parameter. -/
theorem mellinW_inv_mul_log_eventually {κ : ℝ} (hκ₁ : κ < 1) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ q : ℕ, Q ≤ q → ∀ (hq : 0 < q) {X : ℝ} (hX : 0 < X),
        Real.pi ≤ X → κ ≤ (mellinW q X hq hX)⁻¹*Real.log (q:ℝ) := by
  let θ := max 0 κ
  have hθ : 0 ≤ θ := le_max_left _ _
  have hθ₁ : θ < 1 := max_lt_iff.mpr ⟨by norm_num,hκ₁⟩
  let L := max 1 (mellinLambertLogOffset/(1-θ))
  obtain ⟨Q,hQ⟩ := exists_nat_gt (Real.exp L)
  have hQpos : 0 < Q := by exact_mod_cast (Real.exp_pos L).trans hQ
  refine ⟨Q,hQpos,?_⟩
  intro q hqQ hq X hX hπ
  have hqQ' : (Q:ℝ) ≤ q := by exact_mod_cast hqQ
  have hbig : L ≤ Real.log (q:ℝ) := by
    have H := Real.log_le_log (Real.exp_pos L) (hQ.le.trans hqQ')
    simpa only [Real.log_exp] using H
  exact (le_max_right 0 κ).trans (mellinW_inv_mul_log_ge hq hX hπ hθ hθ₁
    ((le_max_left _ _).trans hbig) ((le_max_right _ _).trans hbig))

/-- Explicit positive constant for R = 2 + O(ε) from the actual
compact box; no a ≥ 0 assertion is needed. -/
def saddleDeviation (C : ℝ) : ℝ :=
  endpointRMax C*(1+|Real.log (endpointUMin C)|+|Real.log (endpointRMax C)|+|1-C|)

theorem saddleDeviation_pos (C : ℝ) : 0 < saddleDeviation C := by
  unfold saddleDeviation
  exact mul_pos (endpointRMax_pos C) (by positivity)

theorem saddle_R_near_two
    {C R u ε : ℝ}
    (hR : 0 < R) (hRmax : R ≤ endpointRMax C)
    (huLo : endpointUMin C ≤ u) (huHi : u ≤ endpointRMax C)
    (hε : 0 ≤ ε) (hsolve : 2/R = 1+ε*(Real.log u+1-C)) :
    |R-2| ≤ saddleDeviation C*ε := by
  have hw := (div_eq_iff hR.ne').mp hsolve
  have hEq : R-2 = -(R*ε*(Real.log u+1-C)) := by nlinarith only [hw]
  rw [hEq,abs_neg,abs_mul,abs_mul,abs_of_pos hR,abs_of_nonneg hε]
  have hloglo := Real.log_le_log (endpointUMin_pos C) huLo
  have hloghi := Real.log_le_log ((endpointUMin_pos C).trans_le huLo) huHi
  have hlog : |Real.log u| ≤ |Real.log (endpointUMin C)|+|Real.log (endpointRMax C)| := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [hloglo,neg_abs_le (Real.log (endpointUMin C)),abs_nonneg (Real.log (endpointRMax C))]
    · linarith only [hloghi,le_abs_self (Real.log (endpointRMax C)),abs_nonneg (Real.log (endpointUMin C))]
  have hT : |Real.log u+1-C| ≤
      1+|Real.log (endpointUMin C)|+|Real.log (endpointRMax C)|+|1-C| := by
    rw [show Real.log u+1-C = Real.log u+(1-C) by ring]
    have H := abs_add_le (Real.log u) (1-C)
    linarith only [H,hlog]
  unfold saddleDeviation
  rw [mul_right_comm R ε]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hRmax hT (abs_nonneg _) (endpointRMax_pos C).le) hε

def saddleClearanceBeta (k κ : ℝ) : ℝ := 1-k/κ

def saddleClearanceThreshold (C k κ : ℝ) : ℝ :=
  4*k*saddleDeviation C/(endpointRMin C*saddleClearanceBeta k κ)

/-- The coefficient of ε in the lower bound on the tip coordinate a. -/
def saddleClearanceEpsCoeff (C E k κ : ℝ) : ℝ :=
  endpointRMin C * min (saddleClearanceBeta k κ) (endpointRMin C/2) /
    (2+E*endpointRMax C)

theorem saddleClearanceBeta_pos {k κ : ℝ} (hκ : 0 < κ) (hkκ : k < κ) :
    0 < saddleClearanceBeta k κ :=
  sub_pos.mpr ((div_lt_one hκ).mpr hkκ)

theorem saddleClearanceEpsCoeff_pos {C E k κ : ℝ} (hE : 0 ≤ E)
    (hκ : 0 < κ) (hkκ : k < κ) :
    0 < saddleClearanceEpsCoeff C E k κ := by
  have hRlo := endpointRMin_pos C
  have hRhi := endpointRMax_pos C
  have hβ := saddleClearanceBeta_pos hκ hkκ
  unfold saddleClearanceEpsCoeff
  exact div_pos (mul_pos hRlo (lt_min hβ (by positivity))) (by positivity)

/-- Limit-safe quantitative central clearance in terms of ε.
Split at ε·Deviation = 1−k/κ; this is essential because ε need not
tend to zero uniformly in X. -/
theorem saddle_a_lower_of_log_bounds
    {C E k κ a b u h R lam ε ell : ℝ}
    (hk : 0 < k) (hκ : 0 < κ) (hkκ : k < κ)
    (hell : 0 < ell) (hthr : saddleClearanceThreshold C k κ ≤ ell)
    (hεell : κ ≤ ε*ell)
    (hR : 0 < R) (hu : 0 < u) (hb : 0 ≤ b)
    (he : 0 ≤ ε) (heE : ε ≤ E)
    (hl : (1/2:ℝ) ≤ lam) (hL : lam ≤ 4/3)
    (hLam : lam ≤ 1+k/ell)
    (hS : h = lam*R/(2+ε*R))
    (hU : u = R-h) (hA : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hsolve : 2/R = 1+ε*(Real.log u+1-C)) :
    saddleClearanceEpsCoeff C E k κ*ε ≤ a := by
  obtain ⟨hRL,hRU,huL,huU,_,_,_,_⟩ :=
    endpointSaddle_box hR hu hb he heE hl hL hS hU hb₂ hsolve
  let R₀ := endpointRMin C
  let D := saddleDeviation C
  let B := saddleClearanceBeta k κ
  let m := min B (R₀/2)
  have hD : 0 < D := saddleDeviation_pos C
  have hR₀ : 0 < R₀ := endpointRMin_pos C
  have hB : 0 < B := saddleClearanceBeta_pos hκ hkκ
  have hm : 0 < m := lt_min hB (by positivity)
  have hE := he.trans heE
  have hvar : |R-2| ≤ D*ε := saddle_R_near_two hR hRU huL huU he hsolve
  have hLag : lam-1 ≤ (k/κ)*ε := by
    have H : k/ell ≤ (k/κ)*ε := by
      apply (div_le_iff₀ hell).mpr
      calc
        k = (k/κ)*κ := by field_simp [hκ.ne']
        _ ≤ (k/κ)*(ε*ell) := mul_le_mul_of_nonneg_left hεell (by positivity)
        _ = _ := by ring
    linarith only [hLam,H]
  have hnum : m*ε ≤ ε*R-2*(lam-1) := by
    by_cases hsmall : D*ε ≤ B
    · have hRlow : 1+k/κ ≤ R := by
        have h := (abs_le.mp hvar).1
        change D*ε ≤ 1-k/κ at hsmall
        linarith only [h,hsmall]
      have h₁ := mul_le_mul_of_nonneg_left hRlow he
      have h₂ := mul_le_mul_of_nonneg_right (min_le_left B (R₀/2)) he
      change m*ε ≤ (1-k/κ)*ε at h₂
      nlinarith only [hLag,h₁,h₂]
    · have hth : 4*k*D ≤ ell*(R₀*B) :=
        (div_le_iff₀ (mul_pos hR₀ hB)).mp hthr
      have hLarge : 4*k ≤ ell*R₀*ε := by
        apply (mul_le_mul_iff_left₀ hD).mp
        calc
          _ ≤ ell*(R₀*B) := hth
          _ ≤ ell*R₀*(D*ε) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (by positivity)
          _ = _ := by ring
      have hLagLarge : lam-1 ≤ ε*R₀/4 := by
        have hK : k/ell ≤ ε*R₀/4 := (div_le_iff₀ hell).mpr (by nlinarith only [hLarge])
        linarith only [hLam,hK]
      have h₁ := mul_le_mul_of_nonneg_left hRL he
      have h₂ := mul_le_mul_of_nonneg_right (min_le_right B (R₀/2)) he
      nlinarith only [hLagLarge,h₁,h₂]
  have hd : 0 < 2+ε*R := by positivity
  have hAeq : a = R*(ε*R-2*(lam-1))/(2+ε*R) := by
    rw [hA,hU,hS]
    field_simp [hd.ne']; ring
  have hCoeff :
      saddleClearanceEpsCoeff C E k κ*ε = (R₀*(m*ε))/(2+E*endpointRMax C) := by
    unfold saddleClearanceEpsCoeff m R₀ B
    ring
  rw [hCoeff,hAeq]
  have hN : 0 ≤ ε*R-2*(lam-1) := (mul_nonneg hm.le he).trans hnum
  exact div_le_div₀ (mul_nonneg hR.le hN)
    (mul_le_mul hRL hnum (mul_nonneg hm.le he) hR.le) hd
    (add_le_add_right (mul_le_mul heE hRU hR.le hE) _)

def mellinClearanceKappa (k : ℝ) : ℝ := (1+k)/2

def mellinClearanceLogFloor (C k : ℝ) : ℝ :=
  let κ := mellinClearanceKappa k
  max 1 (max (3*k) (max (mellinLambertLogOffset/(1-κ)) (saddleClearanceThreshold C k κ)))

/-- The coefficient of 1/log q in the positive saddle coordinate. -/
def mellinTipClearanceCoeff (C A₀ k : ℝ) : ℝ :=
  let κ := mellinClearanceKappa k
  saddleClearanceEpsCoeff C (mellinEpsilonUpper A₀) k κ * κ

theorem mellinTipClearanceCoeff_pos {C A₀ k : ℝ}
    (hA₀ : 0 < A₀) (hk : 0 < k) (hk₁ : k < 1) :
    0 < mellinTipClearanceCoeff C A₀ k := by
  let κ := mellinClearanceKappa k
  have hκ : 0 < κ := by unfold κ mellinClearanceKappa; linarith
  have hkκ : k < κ := by unfold κ mellinClearanceKappa; linarith
  exact mul_pos (saddleClearanceEpsCoeff_pos (mellinEpsilonUpper_pos hA₀).le hκ hkκ) hκ

/-- All input scales at explicit finite log q, before passing to an
eventual statement. Quantifies over X and every actual saddle solution;
the proof of a > 0 below does not assume it as a box constraint. -/
theorem mellinSaddle_tip_clearance
    {C A₀ k X a b u h R lam : ℝ} {q : ℕ}
    (hA₀ : 0 < A₀) (hk : 0 < k) (hk₁ : k < 1)
    (hq : 0 < q) (hX : 0 < X) (hπ : Real.pi ≤ X) (hXA : X ≤ A₀*(q:ℝ))
    (hlog : mellinClearanceLogFloor C k ≤ Real.log (q:ℝ))
    (hR : 0 < R) (hu : 0 < u) (hb : 0 ≤ b)
    (hl : (1/2:ℝ) ≤ lam) (hLam : lam ≤ 1+k/Real.log (q:ℝ)) :
    let ε := (mellinW q X hq hX)⁻¹
    h = lam*R/(2+ε*R) → u = R-h → a = u-h → b^2 = 4*u*h →
    2/R = 1+ε*(Real.log u+1-C) →
    1 ≤ Real.log (q:ℝ) ∧
    0 < ε ∧ ε ≤ mellinEpsilonUpper A₀ ∧ mellinClearanceKappa k ≤ ε*Real.log (q:ℝ) ∧
    |R-2| ≤ saddleDeviation C*ε ∧
    mellinTipClearanceCoeff C A₀ k/Real.log (q:ℝ) ≤ a := by
  intro ε hS hU hA hb₂ hsolve
  let κ := mellinClearanceKappa k
  let ell := Real.log (q:ℝ)
  let E := mellinEpsilonUpper A₀
  have hκ : 0 < κ := by unfold κ mellinClearanceKappa; linarith
  have hkκ : k < κ := by unfold κ mellinClearanceKappa; linarith
  have hκ₁ : κ < 1 := by unfold κ mellinClearanceKappa; linarith
  change max 1 (max (3*k) (max (mellinLambertLogOffset/(1-κ)) (saddleClearanceThreshold C k κ))) ≤ ell at hlog
  obtain ⟨hl₁,hlRest⟩ := max_le_iff.mp hlog
  obtain ⟨hl₃,hlRest'⟩ := max_le_iff.mp hlRest
  obtain ⟨hof,hthr⟩ := max_le_iff.mp hlRest'
  have hell : 0 < ell := lt_of_lt_of_le (by norm_num) hl₁
  have hL : lam ≤ 4/3 := by
    have H : k/ell ≤ 1/3 := (div_le_iff₀ hell).mpr (by linarith only [hl₃])
    linarith only [hLam,H]
  obtain ⟨he,heE⟩ := mellinW_inv_le_uniform hq hX hA₀ hXA
  have hεell : κ ≤ ε*ell := mellinW_inv_mul_log_ge hq hX hπ hκ.le hκ₁ hl₁ hof
  have hεmin : κ/ell ≤ ε := (div_le_iff₀ hell).mpr hεell
  have ha := saddle_a_lower_of_log_bounds hk hκ hkκ hell hthr hεell hR hu hb he.le heE
    hl hL hLam hS hU hA hb₂ hsolve
  have ha' : mellinTipClearanceCoeff C A₀ k/ell ≤ a := by
    change saddleClearanceEpsCoeff C E k κ*κ/ell ≤ a
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hεmin
      (saddleClearanceEpsCoeff_pos (mellinEpsilonUpper_pos hA₀).le hκ hkκ).le).trans ha
  obtain ⟨_,hRU,huLo,huHi,_,_,_,_⟩ := endpointSaddle_box hR hu hb he.le heE hl hL hS hU hb₂ hsolve
  exact ⟨hl₁,he,heE,hεell,saddle_R_near_two hR hRU huLo huHi he.le hsolve,ha'⟩

theorem mellin_q_div_log_sq_ge {q : ℝ} (hq : 0 < q) (hl : 0 < Real.log q) :
    Real.log q/6 ≤ q/(Real.log q)^2 := by
  have H := Real.pow_div_factorial_le_exp (Real.log q) hl.le 3
  norm_num at H
  rw [Real.exp_log hq] at H
  exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [H])

/-- Exact scale algebra for Mellin clearance, including a fixed
multiple of rho=(log q)^(-2) and any desired fixed positive guard. -/
theorem mellin_scaled_radius_margin
    {q ε a c κ M P : ℝ}
    (hq : 0 < q) (hl : 0 < Real.log q)
    (hc : 0 < c) (hκ : 0 < κ)
    (heq : κ ≤ ε*Real.log q)
    (ha : c/Real.log q ≤ a)
    (_hM : 0 ≤ M) (_hP : 0 ≤ P)
    (hroom : 2*M/c ≤ Real.log q)
    (hguard : 3*(P+1)/(c*κ) ≤ Real.log q) :
    let ell := Real.log q
    let d := 4*q*ε
    let ρ := 1/ell^2
    4*c*κ*q/ell^2 ≤ d*a ∧
    c/(2*ell) ≤ a-M*ρ ∧
    2*c*κ*q/ell^2 ≤ d*(a-M*ρ) ∧ P < d*(a-M*ρ) := by
  intro ell d ρ
  have hε : κ/ell ≤ ε := (div_le_iff₀ hl).mpr heq
  have hd : 0 < d := by
    have hp := (div_pos hκ hl).trans_le hε
    unfold d
    positivity
  have hrad : M*ρ ≤ c/(2*ell) := by
    change M*(1/ell^2) ≤ c/(2*ell)
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H := (div_le_iff₀ hc).mp hroom
    have H' := mul_le_mul_of_nonneg_right H hl.le
    nlinarith only [H']
  have ham : c/(2*ell) ≤ a-M*ρ := by
    have H : c/ell = 2*(c/(2*ell)) := by ring
    rw [H] at ha
    linarith only [ha,hrad]
  have hκq : (4*q)*(κ/ell) ≤ d := mul_le_mul_of_nonneg_left hε (by positivity)
  have hc' : 0 < c/(2*ell) := by positivity
  have ha' : 0 ≤ a := (div_pos hc hl).le.trans ha
  have ham' : 0 ≤ a-M*ρ := hc'.le.trans ham
  have hs₀ : 4*c*κ*q/ell^2 ≤ d*a := by
    calc
      _ = ((4*q)*(κ/ell))*(c/ell) := by field_simp [hl.ne']
      _ ≤ _ := mul_le_mul hκq ha (by positivity) hd.le
  have hs₁ : 2*c*κ*q/ell^2 ≤ d*(a-M*ρ) := by
    calc
      _ = ((4*q)*(κ/ell))*(c/(2*ell)) := by field_simp [hl.ne']; ring
      _ ≤ _ := mul_le_mul hκq ham hc'.le hd.le
  have H := (div_le_iff₀ (mul_pos hc hκ)).mp hguard
  change 3*(P+1) ≤ ell*(c*κ) at H
  have hstrict : P < 2*c*κ*q/ell^2 := by
    have H' := mul_le_mul_of_nonneg_left (mellin_q_div_log_sq_ge hq hl)
      (by positivity : 0 ≤ 2*c*κ)
    change 2*c*κ*(ell/6) ≤ 2*c*κ*(q/ell^2) at H'
    have H'' : c*κ*ell/3 ≤ 2*c*κ*q/ell^2 := by
      calc
        _ = 2*c*κ*(ell/6) := by ring
        _ ≤ _ := H'
        _ = _ := by ring
    nlinarith only [H,H'']
  exact ⟨hs₀,ham,hs₁,hstrict.trans_le hs₁⟩

/-- For each fixed tube multiple M and required scaled real-part
guard P, one natural threshold works for every X in the window. In
particular choosing P=1 supplies the Mellin half-plane of §4, and
larger fixed guards needed by the weight estimates are also allowed. -/
theorem mellinSaddle_clearance_eventually
    {C A₀ k M P : ℝ} (hA₀ : 0 < A₀) (hk : 0 < k) (hk₁ : k < 1)
    (hM : 0 ≤ M) (hP : 0 ≤ P) :
    let κ := mellinClearanceKappa k
    let c := mellinTipClearanceCoeff C A₀ k
    ∃ Q : ℕ, 0 < Q ∧
    ∀ q : ℕ, Q ≤ q → ∀ (hq : 0 < q) {X a b u h R lam : ℝ} (hX : 0 < X),
      Real.pi ≤ X → X ≤ A₀*(q:ℝ) →
      0<R → 0<u → 0≤b → (1/2:ℝ)≤lam → lam≤1+k/Real.log (q:ℝ) →
      let ε := (mellinW q X hq hX)⁻¹
      let ell := Real.log (q:ℝ)
      let d := 4*(q:ℝ)*ε
      let ρ := 1/ell^2
      h = lam*R/(2+ε*R) → u = R-h → a = u-h → b^2 = 4*u*h →
      2/R = 1+ε*(Real.log u+1-C) →
      0<ε ∧ ε≤mellinEpsilonUpper A₀ ∧ κ≤ε*ell ∧ |R-2|≤saddleDeviation C*ε ∧
      c/ell≤a ∧ 4*c*κ*(q:ℝ)/ell^2≤d*a ∧
      c/(2*ell)≤a-M*ρ ∧ 2*c*κ*(q:ℝ)/ell^2≤d*(a-M*ρ) ∧
      ∀ w : ℂ, a-M*ρ≤w.re → P<((d:ℂ)*w).re := by
  intro κ c
  have hc : 0 < c := mellinTipClearanceCoeff_pos hA₀ hk hk₁
  have hκ : 0 < κ := by unfold κ mellinClearanceKappa; linarith
  let L := max (mellinClearanceLogFloor C k) (max (2*M/c) (3*(P+1)/(c*κ)))
  obtain ⟨Q,hQ⟩ := exists_nat_gt (Real.exp L)
  have hQpos : 0 < Q := by exact_mod_cast (Real.exp_pos L).trans hQ
  refine ⟨Q,hQpos,?_⟩
  intro q hqQ hq X a b u h R lam hX hπ hXA hR hu hb hl hLam ε ell d ρ hS hU hA hb₂ hsolve
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqQ' : (Q:ℝ) ≤ q := by exact_mod_cast hqQ
  have hbig : L ≤ ell := by
    have H := Real.log_le_log (Real.exp_pos L) (hQ.le.trans hqQ')
    simpa only [Real.log_exp] using H
  have hLog : mellinClearanceLogFloor C k ≤ ell := (show mellinClearanceLogFloor C k ≤ L from le_max_left _ _).trans hbig
  have hLogRest : max (2*M/c) (3*(P+1)/(c*κ)) ≤ ell := (le_max_right _ _).trans hbig
  obtain ⟨hroom,hguard⟩ := max_le_iff.mp hLogRest
  obtain ⟨hl₁,he,heE,heq,hvar,ha⟩ :=
    mellinSaddle_tip_clearance hA₀ hk hk₁ hq hX hπ hXA hLog hR hu hb hl hLam hS hU hA hb₂ hsolve
  have hl₀ : 0 < ell := lt_of_lt_of_le (by norm_num) hl₁
  obtain ⟨hs₀,ham,hs₁,hsP⟩ :=
    mellin_scaled_radius_margin hq' hl₀ hc hκ heq ha hM hP hroom hguard
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨he,heE,heq,hvar,ha,hs₀,ham,hs₁,?_⟩
  intro w hw
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact hsP.trans_le (mul_le_mul_of_nonneg_left hw hd)

end Nuttall.DeficitI
