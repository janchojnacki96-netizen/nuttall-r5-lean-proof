import Nuttall.LimitTwoMellinOscillation

/-! Deterministic extraction of alternating real samples from an
oscillatory interval and an absolute error relative to its envelope. -/
namespace Nuttall.LimitTwo

open Set

/-- At exact consecutive phase crossings, a real remainder smaller
than half the positive local amplitude cannot erase the sign.
This does not assume a lower bound on the cosine between crossings. -/
theorem mellin_alternating_samples_at_phase_crossings {θ g amp : ℝ → ℝ}
    {lo hi : ℝ} {k : ℤ} {N : ℕ} (hlo : lo≤hi)
    (hCont : ContinuousOn θ (Icc lo hi)) (hMono : StrictMonoOn θ (Icc lo hi))
    (hStart : θ lo≤(k:ℝ)*Real.pi)
    (hStop : ((k:ℝ)+(N:ℝ))*Real.pi≤θ hi)
    (hAmp : ∀ t∈Icc lo hi, 0<amp t)
    (hError : ∀ t∈Icc lo hi, |g t-amp t*Real.cos (θ t)|≤amp t/2) :
    ∃ s : Fin (N+1) → ℝ,
      StrictMono s ∧ (∀ j, s j∈Icc lo hi ∧ θ (s j)=((k:ℝ)+(j.val:ℝ))*Real.pi) ∧
        ∀ j j' : Fin (N+1), j.val+1=j'.val → g (s j)*g (s j')<0 := by
  have Hpoints (j : Fin (N+1)) : ∃ s∈Icc lo hi, θ s=((k:ℝ)+(j.val:ℝ))*Real.pi := by
    have Hj : (j.val:ℝ)≤N := by exact_mod_cast (show j.val≤N by omega)
    apply intermediate_value_Icc hlo hCont
    refine ⟨hStart.trans ?_,?_⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) Real.pi_pos.le
    · exact (mul_le_mul_of_nonneg_right (add_le_add_right Hj _) Real.pi_pos.le).trans hStop
  choose s HS using Hpoints
  refine ⟨s,?_,HS,?_⟩
  · intro j j' hj
    by_contra! Hle
    have Hθ := hMono.monotoneOn (HS j').1 (HS j).1 Hle
    rw [(HS j').2,(HS j).2] at Hθ
    have HJ : (j.val:ℝ)<j'.val := by exact_mod_cast (show j.val<j'.val from hj)
    have HH := mul_lt_mul_of_pos_right (add_lt_add_right HJ (k:ℝ)) Real.pi_pos
    exact (not_lt_of_ge Hθ) HH
  · intro j j' hj
    let A := Real.cos (θ (s j))
    have hA : |A|=1 := by
      have E : ((k:ℝ)+(j.val:ℝ))*Real.pi=((k+(j.val:ℤ):ℤ):ℝ)*Real.pi := by push_cast; ring
      unfold A
      rw [(HS j).2,E,Real.abs_cos_int_mul_pi]
    have hB : Real.cos (θ (s j'))= -A := by
      have Hj : (j.val:ℝ)+1=(j'.val:ℝ) := by exact_mod_cast hj
      have E : θ (s j')=θ (s j)+Real.pi := by
        rw [(HS j').2,(HS j).2,← Hj]
        ring
      rw [E,Real.cos_add_pi]
    have HP := hAmp (s j) (HS j).1
    have HP' := hAmp (s j') (HS j').1
    have H := abs_le.mp (hError (s j) (HS j).1)
    have H' := abs_le.mp (hError (s j') (HS j').1)
    change - (amp (s j)/2)≤g (s j)-amp (s j)*A ∧
        g (s j)-amp (s j)*A≤amp (s j)/2 at H
    rw [hB] at H'
    have hCases : A=1 ∨ A= -1 := by
      rcases le_total 0 A with h|h
      · left; rwa [abs_of_nonneg h] at hA
      · right; rw [abs_of_nonpos h] at hA; linarith only [hA]
    rcases hCases with ha|ha
    all_goals rw [ha] at H H'
    · simp only [mul_one,mul_neg] at H H'
      exact mul_neg_of_pos_of_neg (by linarith only [H.1,HP]) (by linarith only [H'.2,HP'])
    · simp only [mul_neg,mul_one,neg_neg] at H H'
      exact mul_neg_of_neg_of_pos (by linarith only [H.2,HP]) (by linarith only [H'.1,HP'])

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellin_alternating_samples_at_phase_crossings
