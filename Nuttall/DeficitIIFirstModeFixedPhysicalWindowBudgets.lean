import Nuttall.DeficitIIPhysicalD9WindowBudget
import Nuttall.DeficitIIFirstModeAiryCircleTrace
import Nuttall.DeficitIIFirstModeLensJump
import Nuttall.DeficitIIFirstModeVerticalJump
import Nuttall.DeficitID10ActualNativeGeometry

namespace Nuttall.DeficitII
open Filter Nuttall.DeficitI LensCommonCollar PhysicalCutClearance OuterPhysicalPrefactor Airy Airy.Saddle
open scoped Topology
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4400000 in
/-- Fixed physical geometry and weight caps give both scalar budgets on
the actual five-rank window. No extra polynomial-growth premise is
needed for these fixed constants. -/
theorem firstMode_fixed_physical_d7_d9_budgets_on_window
    (Q : Scales) (dlo dhi R₀ speed count η B K L m Kmax r aL t₀ : ℝ)
    (ht₀ : 0 < t₀) (haL : 0 < aL)
    (center : ℕ → Fin 5 → ℝ) :
    let A := firstModeCircleJumpConstant Q η B K L
    let BL := firstModeLensJumpConstant η B K L m (2*Kmax+1)
    let BV := firstModeVerticalJumpConstant r B K L
    let C₈ := (d10NativeCountConstant Q R₀ dlo dhi count)^2 *
        d8ActualEntryCap Q dlo dhi (d10NativeMiddleSpeed Q R₀ speed)
    ∀ᶠ i in d60WindowFilter t₀ center,
      D7CircleBudget (i.q:ℝ) (i.e^8) (firstModeAiryDecay Q) i.e
        Q.V⁻¹ (firstModeCircleModelCap η B K L) (Real.exp (K/2)) (Real.exp K) ∧
      D9ScalarBudget (i.q:ℝ) (i.e^8) aL (i.e^3/960) A A BL BV C₈ := by
  intro A BL BV C₈
  let k := firstModeAiryDecay Q
  have hk : 0 < k := by
    unfold k firstModeAiryDecay
    exact div_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos Q.U_pos Q.V_pos) _)
  have hc : 0 < Q.V⁻¹ := inv_pos.mpr Q.V_pos
  have hK : 0 ≤ firstModeCircleModelCap η B K L := by
    unfold firstModeCircleModelCap
    positivity
  have hA : 0 ≤ A := by
    unfold A firstModeCircleJumpConstant d7CircleConstant d7AuxConstant
    positivity
  have hBL : 0 ≤ BL := by
    unfold BL firstModeLensJumpConstant lensJumpPrefactor
    positivity
  have hBV : 0 ≤ BV := firstModeVerticalJumpConstant_nonneg r B K L
  have hD9 := firstMode_d9_budget_on_window t₀ aL
    (2 * Real.sqrt 2 * C₈ * d9JumpConstant A A BL BV) 0 ht₀ haL center
    (fun _ => A) (fun _ => A) (fun _ => BL) (fun _ => BV) (fun _ => C₈)
    (Eventually.of_forall (fun _ => ⟨hA,hBL,hBV⟩))
    (Eventually.of_forall (fun i => by simp))
  filter_upwards [
    c77_window_c76_guards t₀ aL ht₀ haL center,
    (tendsto_atTop.1 (c77_window_pow_growth t₀ ht₀ center 14)) (2/k^2),
    (tendsto_atTop.1 (c77_window_pow_growth t₀ ht₀ center 16)) A,
    hD9] with i hGuard h14 h16 hD9i
  have hq : (0:ℝ) < i.q := by exact_mod_cast i.hq
  have he : 0 < i.e := hGuard.1
  have hsize : 2 ≤ (i.q:ℝ)*k^2*i.e^14 := by
    have H := (div_le_iff₀ (pow_pos hk 2)).mp h14
    calc
      2 ≤ ((i.q:ℝ)*i.e^14)*k^2 := H
      _ = (i.q:ℝ)*k^2*i.e^14 := by ring
  exact ⟨firstMode_d7_budget_eps8 hq he hk.le hc hK (Real.exp_pos _).le
    (Real.exp_pos _).le hsize h16,hD9i⟩

end
end Nuttall.DeficitII
