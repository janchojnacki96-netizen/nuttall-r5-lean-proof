import Nuttall.LimitTwoMonicBorder
import Nuttall.LimitTwoMixedMinors
import Mathlib.Data.Nat.Choose.Basic

/-! Strictness from the two monic residual witnesses and weak mixed signs. -/
namespace Nuttall.LimitTwo

open Set Matrix

noncomputable def triangularSign (n : ℕ) : ℝ := (-1 : ℝ)^(n.choose 2)

theorem triangularSign_mul_self (n : ℕ) : triangularSign n * triangularSign n = 1 := by
  unfold triangularSign
  rw [← mul_pow]
  simp

theorem triangularSign_ne_zero (n : ℕ) : triangularSign n ≠ 0 := by
  unfold triangularSign
  exact pow_ne_zero _ (by norm_num)

theorem triangularSign_succ (n : ℕ) :
    triangularSign (n+1) = triangularSign n * (-1 : ℝ)^n := by
  unfold triangularSign
  rw [show (n+1).choose 2 = n + n.choose 2 by simp [Nat.choose_succ_succ' n 1]]
  rw [pow_add, mul_comm]

theorem triangularSign_mul_two (n : ℕ) :
    triangularSign n * triangularSign (n+2) = -1 := by
  have he : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by rw [← mul_pow]; simp
  rw [show n+2 = (n+1)+1 by rfl, triangularSign_succ (n+1), triangularSign_succ n,
    pow_succ]
  calc
    _ = (triangularSign n * triangularSign n) *
        (((-1 : ℝ)^n * (-1 : ℝ)^n) * (-1)) := by ac_rfl
    _ = -1 := by rw [triangularSign_mul_self, he, one_mul, one_mul]

/-- The strict step once the limiting determinants are matched to the
Schur borders. Both nonzero witnesses are supplied by the actual kernel. -/
theorem signed_central_pos_of_monic_borders {N m : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ)
    (hm : N ≤ m) {a e E : ℝ} (he : 0 < e) (hea : e < a)
    (B C : ℝ → ℝ → ℝ)
    (hA : 0 < triangularSign N * A.det)
    (hE : 0 ≤ triangularSign (N+1) * E)
    (hleft : ∀ x ∈ Ioo (a-e) a, 0 ≤ ((-1 : ℝ)^N * triangularSign (N+1)) *
      (monicJetBorder A u (psi m) x).det)
    (hright : ∀ y ∈ Ioo a (a+e), 0 ≤ triangularSign (N+1) *
      (monicJetBorder A u (psi m) y).det)
    (hcross : ∀ x ∈ Ioo (a-e) a, ∀ y ∈ Ioo a (a+e),
      0 ≤ ((-1 : ℝ)^N * triangularSign (N+2)) * C x y)
    (hdet : ∀ x ∈ Ioo (a-e) a, ∀ y ∈ Ioo a (a+e),
      A.det * C x y = (monicJetBorder A u (psi m) x).det *
        (monicJetBorder A u (psi m) y).det - B x y * E) :
    0 < triangularSign (N+1) * E := by
  have hAn := right_ne_zero_of_mul (ne_of_gt hA)
  have ha : 0 < a := he.trans hea
  obtain ⟨x, hx, hx0⟩ := exists_nonzero_monicJetBorder A u hAn hm isOpen_Ioo
    (nonempty_Ioo.mpr (sub_lt_self _ he)) (fun _ hx => (sub_pos.mpr hea).trans hx.1)
  obtain ⟨y, hy, hy0⟩ := exists_nonzero_monicJetBorder A u hAn hm isOpen_Ioo
    (nonempty_Ioo.mpr (lt_add_of_pos_right _ he)) (fun _ hy => ha.trans hy.1)
  let X := triangularSign (N+1) * (monicJetBorder A u (psi m) x).det
  let Y := triangularSign (N+1) * (monicJetBorder A u (psi m) y).det
  have hhx : 0 < (-1 : ℝ)^N * X := by
    refine lt_of_le_of_ne ?_ (mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero
      (triangularSign_ne_zero _) hx0)).symm
    simpa [X, mul_assoc] using hleft x hx
  have hhy : 0 < Y :=
    lt_of_le_of_ne (hright y hy) (mul_ne_zero (triangularSign_ne_zero _) hy0).symm
  have hhc : 0 ≤ -((-1 : ℝ)^N) * (A.det * C x y) := by
    calc
      0 ≤ (triangularSign N * A.det) * (((-1 : ℝ)^N * triangularSign (N+2)) * C x y) :=
        mul_nonneg hA.le (hcross x hx y hy)
      _ = (triangularSign N * triangularSign (N+2)) * ((-1 : ℝ)^N) * (A.det * C x y) := by ac_rfl
      _ = _ := by rw [triangularSign_mul_two, neg_one_mul]
  have hXY : X * Y = (monicJetBorder A u (psi m) x).det *
      (monicJetBorder A u (psi m) y).det := by
    dsimp [X, Y]
    calc
      _ = (triangularSign (N+1) * triangularSign (N+1)) *
          ((monicJetBorder A u (psi m) x).det * (monicJetBorder A u (psi m) y).det) := by ac_rfl
      _ = _ := by rw [triangularSign_mul_self, one_mul]
  exact signed_central_pos_of_mixed_minors hhx hhy hhc hE (triangularSign_ne_zero _)
    (by rw [hXY]; exact hdet x hx y hy)

#print axioms triangularSign_mul_two
#print axioms signed_central_pos_of_monic_borders

end Nuttall.LimitTwo
