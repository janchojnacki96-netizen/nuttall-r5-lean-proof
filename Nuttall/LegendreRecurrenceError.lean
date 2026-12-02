import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Nuttall

/-- Legendre error energy. The two forms below make the unforced
recurrence contractive even at the endpoints x=±1. -/
def legendreErrorEnergy (x v w : ℝ) : ℝ :=
  (v-x*w)^2+(1-x^2)*w^2

private theorem legendreErrorEnergy_swap (x v w : ℝ) :
    legendreErrorEnergy x v w = (x*v-w)^2+(1-x^2)*v^2 := by
  unfold legendreErrorEnergy
  ring

private theorem sq_real_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x^2 ≤ 1 := by
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2

/-- The extra energy norm in one step is at most the forcing size. -/
theorem legendreErrorEnergy_step {x v w b err B η : ℝ}
    (hx : |x| ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hB : 0 ≤ B) (hη : 0 ≤ η) (herr : |err| ≤ η)
    (hprev : legendreErrorEnergy x v w ≤ B^2) :
    legendreErrorEnergy x (x*v+b*(x*v-w)+err) v ≤ (B+η)^2 := by
  have hx₀ : 0 ≤ 1-x^2 := sub_nonneg.mpr (sq_real_le_one_of_abs_le_one hx)
  let a := b*(x*v-w)
  have hscale : b^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hb hb₁ 2
  have hbase : a^2+(1-x^2)*v^2 ≤ B^2 := by
    rw [legendreErrorEnergy_swap] at hprev
    apply le_trans _ hprev
    apply add_le_add _ le_rfl
    rw [show a^2 = b^2*(x*v-w)^2 by dsimp [a]; ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
  have habs : |a| ≤ B :=
    (sq_le_sq₀ (abs_nonneg _) hB).mp (by
      rw [sq_abs]
      linarith only [hbase,mul_nonneg hx₀ (sq_nonneg v)])
  have hcross : a*err ≤ B*η := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul habs herr (abs_nonneg _) hB
  have he2 : err^2 ≤ η^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) herr 2
  unfold legendreErrorEnergy
  rw [show x*v+b*(x*v-w)+err-x*v=a+err by dsimp [a]; ring]
  nlinarith only [hbase,hcross,he2]

/-- Accumulated recurrence error grows at most quadratically in the
degree. The result requires no lower bound for 1−x². -/
theorem abs_legendre_error_le_degree_bound {x ε η : ℝ}
    (hx : |x| ≤ 1) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (e b δ : ℕ → ℝ) (he₀ : e 0 = 0) (he₁ : |e 1| ≤ ε)
    (hb : ∀ n, 0 ≤ b n ∧ b n ≤ 1) (hδ : ∀ n, |δ n| ≤ η)
    (hrec : ∀ n, e (n+2) = x*e (n+1)+b n*(x*e (n+1)-e n)+δ n)
    (n : ℕ) :
    |e n| ≤ (n:ℝ)*ε+(n:ℝ)*((n:ℝ)-1)/2*η := by
  have hE (m : ℕ) : legendreErrorEnergy x (e (m+1)) (e m) ≤ (ε+(m:ℝ)*η)^2 := by
    induction m with
    | zero =>
      have h := pow_le_pow_left₀ (abs_nonneg _) he₁ 2
      simpa [legendreErrorEnergy,he₀,sq_abs] using h
    | succ m ih =>
      rw [show m.succ+1=m+2 by omega,hrec]
      have h := legendreErrorEnergy_step hx (hb m).1 (hb m).2
        (show 0 ≤ ε+(m:ℝ)*η by positivity) hη (hδ m) ih
      convert h using 1
      push_cast
      ring
  have hdiff (m : ℕ) : |e (m+1)-x*e m| ≤ ε+(m:ℝ)*η := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    have H := hE m
    unfold legendreErrorEnergy at H
    exact (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (sq_real_le_one_of_abs_le_one hx)) (sq_nonneg _))).trans H
  induction n with
  | zero => simp [he₀]
  | succ n ih =>
    have H : |x*e n| ≤ |e n| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hx
    have H' := (abs_add_le (x*e n) (e (n+1)-x*e n)).trans
      (add_le_add (H.trans ih) (hdiff n))
    rw [show x*e n+(e (n+1)-x*e n)=e (n+1) by ring] at H'
    push_cast
    nlinarith only [H']

/-- Certificate replay needs only the tested prefix, not an infinite
bound on the values of the executable recurrence. -/
theorem abs_legendre_error_le_degree_bound_prefix {x ε η : ℝ}
    (hx : |x| ≤ 1) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (e b δ : ℕ → ℝ) (he₀ : e 0 = 0) (he₁ : |e 1| ≤ ε)
    (n : ℕ)
    (hb : ∀ j, j+2 ≤ n → 0 ≤ b j ∧ b j ≤ 1) (hδ : ∀ j, j+2 ≤ n → |δ j| ≤ η)
    (hrec : ∀ j, j+2 ≤ n → e (j+2) = x*e (j+1)+b j*(x*e (j+1)-e j)+δ j) :
    |e n| ≤ (n:ℝ)*ε+(n:ℝ)*((n:ℝ)-1)/2*η := by
  have hE (m : ℕ) (hm : m+1 ≤ n) : legendreErrorEnergy x (e (m+1)) (e m) ≤ (ε+(m:ℝ)*η)^2 := by
    induction m with
    | zero =>
      have h := pow_le_pow_left₀ (abs_nonneg _) he₁ 2
      simpa [legendreErrorEnergy,he₀,sq_abs] using h
    | succ m ih =>
      rw [show m.succ+1=m+2 by omega,hrec m (by omega)]
      have hmn : m+2 ≤ n := by omega
      have h := legendreErrorEnergy_step hx (hb m hmn).1 (hb m hmn).2
        (show 0 ≤ ε+(m:ℝ)*η by positivity) hη (hδ m hmn) (ih (by omega))
      convert h using 1
      push_cast
      ring
  have hdiff (m : ℕ) (hm : m+1 ≤ n) : |e (m+1)-x*e m| ≤ ε+(m:ℝ)*η := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    have H := hE m hm
    unfold legendreErrorEnergy at H
    exact (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (sq_real_le_one_of_abs_le_one hx)) (sq_nonneg _))).trans H
  have H (m : ℕ) (hm : m ≤ n) : |e m| ≤ (m:ℝ)*ε+(m:ℝ)*((m:ℝ)-1)/2*η := by
    induction m with
    | zero => simp [he₀]
    | succ m ih =>
      have H : |x*e m| ≤ |e m| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hx
      have H' := (abs_add_le (x*e m) (e (m+1)-x*e m)).trans
        (add_le_add (H.trans (ih (by omega))) (hdiff m (by omega)))
      rw [show x*e m+(e (m+1)-x*e m)=e (m+1) by ring] at H'
      push_cast
      nlinarith only [H']
  exact H n le_rfl

#print axioms legendreErrorEnergy_step
#print axioms abs_legendre_error_le_degree_bound
#print axioms abs_legendre_error_le_degree_bound_prefix

end Nuttall
