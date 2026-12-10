import Nuttall.DeficitIMellinSaddleClearance

/-! A simultaneous log threshold for the original Mellin rank, not
an independently chosen parameter or radius. -/
namespace Nuttall.DeficitI.SharedMellinJumpRank

theorem exists_rank_log_floor (H : ℝ) :
    ∃ Q : ℕ, 0<Q ∧ ∀ q : ℕ, Q≤q → H≤Real.log (q:ℝ) := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (Real.exp H)
  refine ⟨Q,?_,?_⟩
  · exact_mod_cast (Real.exp_pos H).trans hQ
  intro q hq
  have hq' : (Q:ℝ)≤q := by exact_mod_cast hq
  have J := Real.log_le_log (Real.exp_pos H) (hQ.le.trans hq')
  simpa only [Real.log_exp] using J

theorem half_le_actual_epsilon_mul_log {q : ℕ} {X : ℝ} (hq : 0<q) (hX : 0<X)
    (hπ : Real.pi≤X) (hlog : 1≤Real.log (q:ℝ))
    (hoff : mellinLambertLogOffset/(1-(1/2:ℝ))≤Real.log (q:ℝ)) :
    (1/2:ℝ)≤(mellinW q X hq hX)⁻¹*Real.log (q:ℝ) :=
  mellinW_inv_mul_log_ge hq hX hπ (by norm_num) (by norm_num) hlog hoff

end Nuttall.DeficitI.SharedMellinJumpRank
