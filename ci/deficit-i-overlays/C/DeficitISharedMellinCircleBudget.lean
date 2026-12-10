import Nuttall.DeficitIAiryD7Certificate
import Nuttall.DeficitISharedMellinJumpRank

/-! D7 depends on the product κ ε. The actual Mellin estimate is
ε log q ≥ 1/2; use that estimate without modifying either physical
parameter in the resulting certificate. -/
namespace Nuttall.DeficitI.SharedMellinCircleBudget

open Nuttall.DeficitI.Airy.Saddle
open Nuttall.DeficitI.SharedMellinJumpRank

noncomputable section

theorem d7_budget_of_fractional_mellin
    {q ρ κ ε c K W M b γ : ℝ}
    (hq : 0<q) (hlog : 1≤Real.log q) (hc : 0<c)
    (hK : 0≤K) (hW : 0≤W) (hM : 0≤M)
    (hb : 0<b) (hκ : b≤κ) (hγ : 0<γ) (hε : γ≤ε*Real.log q)
    (hρ : ρ=1/(Real.log q)^2 ∨ ρ=1/(Real.log q)^3)
    (hthreshold : 40320≤(γ*b)*Real.log q)
    (hsmall : 40320*(2*d7CircleConstant c K W M)≤(Real.log q)^2) :
    D7CircleBudget q ρ κ ε c K W M := by
  have hl : 0<Real.log q := zero_lt_one.trans_le hlog
  have hε' : 1/Real.log q≤ε/γ := by
    apply (div_le_div_iff₀ hl hγ).mpr
    simpa only [one_mul] using hε
  obtain ⟨hq',hρ',hc',hK',hW',hM',habs,hhalf⟩ :=
    d7_circle_budget_of_manuscript q ρ (γ*κ) (ε/γ) c K W M (γ*b)
      hq hlog hc hK hW hM (mul_pos hγ hb) (mul_le_mul_of_nonneg_left hκ hγ.le)
      hε' hρ hthreshold hsmall
  have hprod : q*(γ*κ)*(ε/γ)=q*κ*ε := by field_simp
  exact ⟨hq',hρ',hc',hK',hW',hM',by simpa only [hprod] using habs,hhalf⟩

/-- A common rank threshold for the exact physical λ-independent
Mellin parameter and log-squared radius. The geometric lower bound
b ≤ κ still has to come from the actual common endpoint chart. -/
theorem exists_actual_mellin_circle_budget
    {b c K W M : ℝ} (hb : 0<b) (hc : 0<c) (hK : 0≤K) (hW : 0≤W) (hM : 0≤M) :
    ∃ Q : ℕ, 0<Q ∧ ∀ q : ℕ, Q≤q → ∀ (hq : 0<q) {X : ℝ} (hX : 0<X),
      Real.pi≤X → ∀ {κ : ℝ}, b≤κ →
      D7CircleBudget q (1/(Real.log (q:ℝ))^2) κ
        (mellinW q X hq hX)⁻¹ c K W M := by
  let γ := (1/2:ℝ)
  let T := 40320*(2*d7CircleConstant c K W M)
  let A := max 1 (max (mellinLambertLogOffset/(1-γ)) (max (40320/(γ*b)) T))
  obtain ⟨Q,hQ,hA⟩ := exists_rank_log_floor A
  refine ⟨Q,hQ,?_⟩
  intro q hqQ hq X hX hπ κ hκ
  have hAq := hA q hqQ
  have hlog : 1≤Real.log (q:ℝ) := (le_max_left _ _).trans hAq
  have hoff : mellinLambertLogOffset/(1-γ)≤Real.log (q:ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hAq
  have hbig : 40320/(γ*b)≤Real.log (q:ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hAq
  have hT : T≤Real.log (q:ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hAq
  have hγ : 0<γ := by norm_num [γ]
  have hε := half_le_actual_epsilon_mul_log hq hX hπ hlog hoff
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hmul : 40320≤(γ*b)*Real.log (q:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (mul_pos hγ hb)).mp hbig
  have hTsq : T≤(Real.log (q:ℝ))^2 := hT.trans (by
    nlinarith only [mul_nonneg (show 0≤Real.log (q:ℝ) from zero_le_one.trans hlog)
      (sub_nonneg.mpr hlog)])
  exact d7_budget_of_fractional_mellin hq' hlog hc hK hW hM hb hκ hγ hε
    (Or.inl rfl) hmul hTsq

end
end Nuttall.DeficitI.SharedMellinCircleBudget

#print axioms Nuttall.DeficitI.SharedMellinCircleBudget.d7_budget_of_fractional_mellin
#print axioms Nuttall.DeficitI.SharedMellinCircleBudget.exists_actual_mellin_circle_budget
