import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Nuttall

open scoped BigOperators Nat

private def cosineTaylor (q : ℚ) : ℚ :=
  ∑ n ∈ Finset.range 16, (-1:ℚ)^n*q^(2*n)/((2*n)!:ℚ)

private theorem abs_cos_sub_taylor_sixteen {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 16/5) :
    |Real.cos x - ∑ n ∈ Finset.range 16, (-1:ℝ)^n*x^(2*n)/((2*n)!:ℝ)| ≤
      (1/2^62 : ℝ) := by
  let f (n : ℕ) : ℝ := x^(2*n)/((2*n)!:ℝ)
  let a (n : ℕ) : ℝ := (-1:ℝ)^n*f n
  have ha : Summable a := by
    simpa only [a,f,mul_div_assoc] using (Real.hasSum_cos x).summable
  have hf : Summable (fun n => f (n+16)) := by
    exact (Real.summable_pow_div_factorial x).comp_injective (fun m n h => by omega)
  have hanti : Antitone (fun n => f (n+16)) := by
    apply antitone_nat_of_succ_le
    intro n
    let j := n+16
    change x^(2*(j+1))/((2*(j+1))!:ℝ) ≤ x^(2*j)/((2*j)!:ℝ)
    rw [show 2*(j+1)=2*j+1+1 by omega, pow_succ, pow_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hJ : (16:ℝ) ≤ j := by exact_mod_cast (show 16 ≤ j by omega)
    have hX : x^2 ≤ (2*(j:ℝ)+1)*(2*(j:ℝ)+1+1) := by
      have hsq : x^2 ≤ (16/5:ℝ)^2 := pow_le_pow_left₀ hx₀ hx 2
      have H : (32+1:ℝ)*(32+1+1) ≤ (2*(j:ℝ)+1)*(2*(j:ℝ)+1+1) := by gcongr <;> linarith
      exact hsq.trans (by norm_num at H ⊢; linarith)
    have H := mul_le_mul_of_nonneg_left hX
      (show 0 ≤ x^(2*j)*((2*j)!:ℝ) by positivity)
    push_cast at H
    linear_combination H
  have hs : Real.cos x = ∑' n : ℕ, a n := by
    simpa only [a,f,mul_div_assoc] using (Real.cos_eq_tsum x)
  have htail : (fun n => a (n+16)) = fun n => (-1:ℝ)^n * f (n+16) := by
    funext n
    norm_num [a,pow_add]
  rw [hs, ← ha.sum_add_tsum_nat_add 16, htail]
  simp only [a,f,mul_div_assoc,add_sub_cancel_left]
  have H := alternating_series_error_bound (fun n => f (n+16)) hanti hf 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] at H
  apply H.trans
  change x^(2*16)/((2*16)!:ℝ) ≤ _
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx₀ hx _) (by positivity)).trans ?_
  norm_num [Nat.factorial]

private def piNodal : ℚ := 314159265358979323846/10^20

/-- Rational cosine sample at the Chebyshev angular lattice. -/
def schurCosineNode (j N : ℕ) : ℚ :=
  (1+cosineTaylor (piNodal*j/N))/2

theorem abs_schurCosineNode_error {j N : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    |(schurCosineNode j N:ℝ)-(1+Real.cos (Real.pi*j/N))/2| ≤ (1/2^60:ℝ) := by
  let x := (piNodal:ℝ)*(j:ℝ)/(N:ℝ)
  let y := Real.pi*(j:ℝ)/(N:ℝ)
  have hπ₀ : 0 ≤ (piNodal:ℝ) := by norm_num [piNodal]
  have hπ : (piNodal:ℝ) ≤ 16/5 := by norm_num [piNodal]
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hjr : (j:ℝ) ≤ N := by exact_mod_cast hj
  have hq : (j:ℝ)/(N:ℝ) ≤ 1 := (div_le_one hNr).2 hjr
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ 16/5 := by
    dsimp only [x]
    rw [mul_div_assoc]
    exact (mul_le_of_le_one_right hπ₀ hq).trans hπ
  have hPP : |(piNodal:ℝ)-Real.pi| ≤ (1/10^20:ℝ) := by
    have hL := Real.pi_gt_d20
    have hU := Real.pi_lt_d20
    norm_num [piNodal] at *
    exact abs_le.mpr ⟨by linarith only [hU],by linarith only [hL]⟩
  have hdist : |x-y| ≤ (1/10^20:ℝ) := by
    rw [show x-y = ((piNodal:ℝ)-Real.pi)*((j:ℝ)/(N:ℝ)) from by dsimp [x,y]; ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/(N:ℝ))]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans hPP
  have hcos := (Real.abs_cos_sub_cos_le x y).trans hdist
  have H := abs_cos_sub_taylor_sixteen hx₀ hx
  let S := ∑ n ∈ Finset.range 16, (-1:ℝ)^n*x^(2*n)/((2*n)!:ℝ)
  change |Real.cos x-S| ≤ _ at H
  have hcast : (schurCosineNode j N:ℝ) = (1+S)/2 := by
    unfold schurCosineNode cosineTaylor
    push_cast
    rfl
  rw [hcast, show (1+S)/2-(1+Real.cos y)/2 = (S-Real.cos y)/2 by ring, abs_div]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hsum : |S-Real.cos y| ≤ (1/2^62:ℝ)+(1/10^20:ℝ) := by
    rw [show S-Real.cos y = (S-Real.cos x)+(Real.cos x-Real.cos y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_sub_comm S]
    exact add_le_add H hcos
  linarith only [hsum]

#print axioms abs_schurCosineNode_error

end Nuttall
