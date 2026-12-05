import Nuttall.SectorDyadicSummability
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Nat.Find

namespace Nuttall

open Filter

/-- A positive minimum radius and a sublinear geometric bound for
closed-ball counts suffice for absolute summability of reciprocals.
The count carries whatever multiplicity was built into the index type. -/
theorem summable_inv_of_geometric_cut_count {α : Type*} (r : α → ℝ)
    [∀ n : ℕ, Fintype {a : α // r a ≤ (16:ℝ)^n}]
    {b C : ℝ} (hb : 0<b) (hmin : ∀ a, b≤r a)
    (hC : ∀ n : ℕ, (Fintype.card {a : α // r a ≤ (16:ℝ)^n}:ℝ) ≤ C*8^n) :
    Summable (fun a => (r a)⁻¹) := by
  classical
  have hex (a : α) : ∃ n : ℕ, r a≤(16:ℝ)^(n+1) := by
    have H := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<16)).eventually_ge_atTop (r a)
    obtain ⟨k,hk⟩ := H.exists
    exact ⟨k,hk.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))⟩
  let shell (a : α) := Nat.find (hex a)
  have hc' (a : α) : r a≤(16:ℝ)^(shell a+1) := Nat.find_spec (hex a)
  let embed (n : ℕ) (a : {a : α // shell a=n}) : {a : α // r a≤(16:ℝ)^(n+1)} :=
    ⟨a.val,by simpa only [a.property] using hc' a.val⟩
  have hinj (n : ℕ) : Function.Injective (embed n) := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun x : {a : α // r a≤(16:ℝ)^(n+1)} => x.val) h
  letI (n : ℕ) : Fintype {a : α // shell a=n} := Fintype.ofInjective (embed n) (hinj n)
  let A := max 1 b⁻¹
  have hA₁ : 1≤A := le_max_left _ _
  apply summable_of_sixteen_shell_eight_count shell (fun a => (r a)⁻¹)
    (fun a => inv_nonneg.mpr (hb.le.trans (hmin a))) (A:=A) (C:=8*C)
    (zero_le_one.trans hA₁)
  · intro a
    by_cases h : shell a=0
    · rw [h,pow_zero,mul_one]
      exact (inv_anti₀ hb (hmin a)).trans (le_max_right _ _)
    · have hlt : shell a-1 < shell a := by omega
      have hn := Nat.find_min (hex a) hlt
      have hN : shell a-1+1=shell a := by omega
      rw [hN] at hn
      have H := inv_anti₀ (show (0:ℝ)<(16:ℝ)^(shell a) by positivity) (lt_of_not_ge hn).le
      have H' : (r a)⁻¹≤((1:ℝ)/16)^(shell a) := by
        simpa only [one_div,inv_pow] using H
      exact H'.trans (le_mul_of_one_le_left (by positivity) hA₁)
  · intro n
    have H := Fintype.card_le_of_injective (embed n) (hinj n)
    have H' : (Fintype.card {a : α // shell a=n}:ℝ) ≤
        (Fintype.card {a : α // r a≤(16:ℝ)^(n+1)}:ℝ) := by exact_mod_cast H
    exact H'.trans ((hC (n+1)).trans_eq (by rw [pow_succ]; ring))

#print axioms summable_inv_of_geometric_cut_count

end Nuttall
