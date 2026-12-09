import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite moments of the positive first-mode weights in §5.4. -/
namespace Nuttall.LimitTwo
open scoped BigOperators

noncomputable def finiteMean {ι : Type*} [Fintype ι] (p x : ι → ℝ) : ℝ :=
  ∑ i, p i*x i
noncomputable def finiteVariance {ι : Type*} [Fintype ι] (p x : ι → ℝ) : ℝ :=
  finiteMean p (fun i => (x i - finiteMean p x)^2)

theorem finiteVariance_nonneg {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) : 0 ≤ finiteVariance p x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

theorem finiteVariance_eq_second_sub {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (h₁ : ∑ i, p i = 1) :
    finiteVariance p x = finiteMean p (fun i => (x i)^2) - (finiteMean p x)^2 := by
  let m := finiteMean p x
  change (∑ i, p i*(x i-m)^2) = _ - m^2
  have E (i : ι) : p i*(x i-m)^2 = p i*x i^2 - (p i*x i)*(2*m) + p i*m^2 := by ring
  simp_rw [E, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h₁, one_mul]
  change finiteMean p (fun i => (x i)^2) - m*(2*m) + m^2 = _
  ring

/-- Oppositely ordered finite data have nonpositive covariance, using
the symmetric product of pairwise differences. -/
theorem finiteMean_mul_le_of_opposite {ι : Type*} [Fintype ι] (p x y : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h₁ : ∑ i, p i = 1)
    (hopp : ∀ i j, (x i-x j)*(y i-y j) ≤ 0) :
    finiteMean p (fun i => x i*y i) ≤ finiteMean p x * finiteMean p y := by
  have H : (∑ i, ∑ j, (p i*p j)*((x i-x j)*(y i-y j))) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp i) (hp j)) (hopp i j)
  have E (i j : ι) : (p i*p j)*((x i-x j)*(y i-y j)) =
      (p i*(x i*y i))*p j - (p i*x i)*(p j*y j) -
        (p i*y i)*(p j*x j) + p i*(p j*(x j*y j)) := by ring
  simp_rw [E, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, h₁, mul_one, one_mul] at H
  change finiteMean p (fun i => x i*y i) - finiteMean p x * finiteMean p y -
    finiteMean p y * finiteMean p x + finiteMean p (fun i => x i*y i) ≤ 0 at H
  linarith

/-- A detailed-balance recurrence with decreasing birth rates bounds
both mean and variance by the maximal birth rate. -/
theorem finite_index_mean_variance_le {n : ℕ} (p rate : Fin (n+1) → ℝ)
    (u : ℝ) (hp : ∀ i, 0 ≤ p i) (h₁ : ∑ i, p i = 1)
    (hcap : ∀ i, rate i ≤ u) (hRate : Antitone rate) (hlast : rate (Fin.last n) = 0)
    (hstep : ∀ j : Fin n, p j.succ * (j.val+1 : ℝ) = p j.castSucc * rate j.castSucc) :
    finiteMean p (fun j => (j.val : ℝ)) ≤ u ∧
      finiteVariance p (fun j => (j.val : ℝ)) ≤ u := by
  let x (j : Fin (n+1)) := (j.val : ℝ)
  have hm : finiteMean p x = finiteMean p rate := by
    unfold finiteMean
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [x, Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      mul_zero, zero_add, hlast, add_zero, hstep]
  have hsecond : finiteMean p (fun i => (x i)^2) =
      finiteMean p (fun i => x i*rate i) + finiteMean p rate := by
    unfold finiteMean
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => p i * (x i * rate i)),
      Fin.sum_univ_castSucc (fun i => p i * rate i)]
    simp only [x, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, hlast, add_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (p i.succ*(i.val+1 : ℝ))*(i.val+1) := by ring
      _ = _ := by rw [hstep]; ring
  have hmean : finiteMean p rate ≤ u := by
    unfold finiteMean
    calc
      _ ≤ ∑ j, p j*u := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcap j) (hp j)
      _ = _ := by rw [← Finset.sum_mul, h₁, one_mul]
  have hcov := finiteMean_mul_le_of_opposite p x rate hp h₁ (by
    intro i j
    rcases le_total i j with hij | hij
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by dsimp [x]; exact_mod_cast (show i.val ≤ j.val from hij))) (sub_nonneg.mpr (hRate hij))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by dsimp [x]; exact_mod_cast (show j.val ≤ i.val from hij))) (sub_nonpos.mpr (hRate hij)))
  change finiteMean p x ≤ u ∧ finiteVariance p x ≤ u
  rw [finiteVariance_eq_second_sub _ _ h₁, hsecond, hm] at *
  constructor
  · exact hmean
  · nlinarith only [hcov, hmean]

#print axioms finiteVariance_eq_second_sub
#print axioms finiteMean_mul_le_of_opposite
#print axioms finite_index_mean_variance_le
end Nuttall.LimitTwo
