import Nuttall.DeficitIID9ExplicitBudget
import Nuttall.DeficitIIFirstModeWindowCorrectionDecay

namespace Nuttall.DeficitII

open Filter
open Nuttall.DeficitI
open scoped Topology

noncomputable section

/-- Scalar contraction on the exact shared window, provided the actual
jump/operator product is polynomially bounded in inverse epsilon.
Separates this scalar bookkeeping from the geometric producer of that bound. -/
theorem firstMode_d9_budget_on_window
    (t₀ aL K : ℝ) (N : ℕ) (ht₀ : 0 < t₀) (haL : 0 < aL)
    (center : ℕ → Fin 5 → ℝ)
    (Ap Am BL BV C8 : D60WindowPoint t₀ center → ℝ)
    (hNonneg : ∀ᶠ i in d60WindowFilter t₀ center,
      0 ≤ Ap i ∧ 0 ≤ BL i ∧ 0 ≤ BV i)
    (hPoly : ∀ᶠ i in d60WindowFilter t₀ center,
      (2 * Real.sqrt 2 * C8 i * d9JumpConstant (Ap i) (Am i) (BL i) (BV i)) *
        i.e^N ≤ K) :
    ∀ᶠ i in d60WindowFilter t₀ center,
      D9ScalarBudget (i.q:ℝ) (i.e^8) aL (i.e^3/960)
        (Ap i) (Am i) (BL i) (BV i) (C8 i) := by
  filter_upwards [
    c77_window_c76_guards t₀ aL ht₀ haL center,
    (tendsto_atTop.1 (c77_window_pow_growth t₀ ht₀ center (32+N))) K,
    hNonneg,hPoly] with i hguard hbig hnn hp
  obtain ⟨he,he1,hV,hL⟩ := hguard
  have hq : (0:ℝ) < i.q := by exact_mod_cast i.hq
  have h12 : (i.e^8)^(3/2:ℝ) = i.e^12 := by
    rw [← Real.rpow_natCast_mul he.le 8 (3/2)]
    norm_num
  have hMon : i.e^18 ≤ i.e^12 := by
    rw [show (18:ℕ) = 12+6 by decide,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg he.le _) (pow_le_one₀ he.le he1)
  apply firstMode_d9_budget_eps8 hq he hnn.1 hnn.2.1 hnn.2.2 haL.le
      (by positivity)
  · rw [h12]
    exact hL.trans (mul_le_mul_of_nonneg_left hMon (by positivity))
  · rw [h12]
    convert hV using 1 <;> ring
  · by_contra! hBad
    apply (not_lt_of_ge (show (2 * Real.sqrt 2 * C8 i *
      d9JumpConstant (Ap i) (Am i) (BL i) (BV i)) * i.e^N ≤
        ((i.q:ℝ)*i.e^32)*i.e^N from ?_))
      (mul_lt_mul_of_pos_right hBad (pow_pos he N))
    calc
      _ ≤ K := hp
      _ ≤ (i.q:ℝ)*i.e^(32+N) := hbig
      _ = ((i.q:ℝ)*i.e^32)*i.e^N := by rw [pow_add,mul_assoc]

end
end Nuttall.DeficitII
