import Nuttall.DeficitIComplexReduction
import Nuttall.DeficitISecondOrderReduction
import Nuttall.PsiSmoothness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Filter Set
open scoped Topology ContDiff

/-- Only the half-line nonvanishing problem for the new rank window; no
continuity of the chosen family of physical contours is imposed. -/
def ComplexWindowNonzeroSecondOrder1400 (δ : ℝ) : Prop :=
  ∀ᶠ q : ℕ in atTop,
    ∀ p : ℕ, q < p → p ≤ q + ⌊(q : ℝ) / secondOrderWindowDenom δ (q : ℝ)⌋₊ →
      ∀ t : ℝ, 0 ≤ t → Real.pi ≤ thetaScale t →
        thetaScale t ≤ 1400*(q:ℝ) → wronskian (psi (2*q)) p t ≠ 0

private theorem continuous_signed_psi_wronskian_secondOrder (m p : ℕ) :
    Continuous (fun t : ℝ => (-1:ℝ)^(p*(p-1)/2) * wronskian (psi m) p t) := by
  have hj (i j : Fin p) : Continuous (iteratedDeriv (i.val+j.val) (psi m)) :=
    (contDiff_iff_iteratedDeriv.mp (contDiff_psi m)).1 _ (by simp)
  have hm : Continuous (fun t : ℝ =>
      Matrix.of (fun i j : Fin p => iteratedDeriv (i.val+j.val) (psi m) t)) := by
    change Continuous (fun (t : ℝ) (i j : Fin p) =>
      iteratedDeriv (i.val+j.val) (psi m) t)
    exact continuous_pi (fun i => continuous_pi (fun j => hj i j))
  have hw : wronskian (psi m) p = (fun t : ℝ =>
      (Matrix.of (fun i j : Fin p => iteratedDeriv (i.val+j.val) (psi m) t)).det) := by
    funext t
    rfl
  have hwc : Continuous (wronskian (psi m) p) := by
    rw [hw]
    exact hm.matrix_det
  exact continuous_const.mul hwc

private theorem secondOrderDenom_bounds_for_sign (δ : ℝ) :
    ∀ᶠ r : ℕ in atTop,
      1 ≤ Real.log (r : ℝ) ∧
      4 ≤ 1 + secondOrderWindowDenom δ (r : ℝ) ∧
      1 + secondOrderWindowDenom δ (r : ℝ) ≤ 2 * Real.log (r : ℝ) := by
  have hL : Tendsto (fun r : ℕ => Real.log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto
      (fun r : ℕ => Real.log (Real.log (r : ℝ)) / Real.log (r : ℝ))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  let C := (1 : ℝ) - Real.log Real.pi + δ
  filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ)),
    hL.eventually (eventually_ge_atTop (2 * (4 - C))),
    hL.eventually (eventually_ge_atTop C),
    (tendsto_order.1 hLL).2 (1/2) (by norm_num)] with r h1 hbig hC hr
  have hLp : 0 < Real.log (r : ℝ) := zero_lt_one.trans_le h1
  have hLL₁ : Real.log (Real.log (r : ℝ)) < (1/2 : ℝ) * Real.log (r : ℝ) :=
    (div_lt_iff₀ hLp).1 hr
  have hLL₀ := Real.log_nonneg h1
  dsimp only [C] at hbig hC
  unfold secondOrderWindowDenom
  exact ⟨h1, by linarith only [hbig, hLL₁], by linarith only [hC, hLL₀]⟩


theorem eventually_secondOrder_window_rank_cap (δ : ℝ) :
    ∀ᶠ q : ℕ in atTop,
      3 * (q + ⌊(q : ℝ) / secondOrderWindowDenom δ (q : ℝ)⌋₊) ≤ 4 * q := by
  filter_upwards [secondOrderDenom_bounds_for_sign δ] with q hq
  have hD : 3 ≤ secondOrderWindowDenom δ (q : ℝ) := by linarith only [hq.2.1]
  have hFloor : (⌊(q : ℝ) / secondOrderWindowDenom δ (q : ℝ)⌋₊ : ℝ) ≤ (q : ℝ) / 3 :=
    (Nat.floor_le (div_nonneg (Nat.cast_nonneg q) (by linarith))).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by norm_num) hD)
  have hn : 3 * ⌊(q : ℝ) / secondOrderWindowDenom δ (q : ℝ)⌋₊ ≤ q := by
    exact_mod_cast (show (3:ℝ) * (⌊(q : ℝ) / secondOrderWindowDenom δ (q : ℝ)⌋₊ : ℝ) ≤
      (q : ℝ) by linarith only [hFloor])
  omega

/-- Large X and small p already hold in the sharper window. Transport the
large-X sign to each fixed small X by continuity at the unchanged (p,q). -/
theorem eventually_secondOrder_sign_window_of_nonzero {δ : ℝ}
    (hNonzero : ComplexWindowNonzeroSecondOrder1400 δ) :
    ∀ᶠ q : ℕ in atTop, signRegularWronskians (2*q)
        (q + ⌊(q : ℝ) / secondOrderWindowDenom δ (q : ℝ)⌋₊) := by
  unfold ComplexWindowNonzeroSecondOrder1400 at hNonzero
  have hLarge := large_region_1400
  unfold LargeRegionInput at hLarge
  filter_upwards [eventually_signRegularWronskians_two_mul, hNonzero, hLarge,
    eventually_secondOrder_window_rank_cap δ] with q hSmall hN hL hRank
  intro p hp₁ hqP t ht
  by_cases hpq : p ≤ q
  · exact hSmall p hp₁ hpq t ht
  have hp : q < p := lt_of_not_ge hpq
  by_cases htLarge : 1400*(q:ℝ) ≤ thetaScale t
  · exact hL p hp₁ ((Nat.mul_le_mul_left 3 hqP).trans hRank) t ht htLarge
  have hT : thetaScale t ≤ 1400*(q:ℝ) := (lt_of_not_ge htLarge).le
  have hπ : Real.pi ≤ thetaScale t := by
    unfold thetaScale
    exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp (by linarith))
  let T : ℝ := Real.log (1400*(q:ℝ)/Real.pi)/4
  have hscalePos : 0 < 1400*(q:ℝ) := Real.pi_pos.trans_le (hπ.trans hT)
  have hratio : 0 < 1400*(q:ℝ)/Real.pi := div_pos hscalePos Real.pi_pos
  have hTscale : thetaScale T = 1400*(q:ℝ) := by
    change Real.pi*Real.exp (4*T) = 1400*(q:ℝ)
    have hT₄ : 4*T = Real.log (1400*(q:ℝ)/Real.pi) := by dsimp only [T]; ring
    rw [hT₄, Real.exp_log hratio]
    field_simp [Real.pi_ne_zero] <;> ring
  have hmono : StrictMono thetaScale := by
    intro x y hxy
    change Real.pi*Real.exp (4*x) < Real.pi*Real.exp (4*y)
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith only [hxy])) Real.pi_pos
  have htt : t ≤ T := hmono.le_iff_le.mp (hT.trans_eq hTscale.symm)
  have hrank : 3*p ≤ 4*q := (Nat.mul_le_mul_left 3 hqP).trans hRank
  let f : ℝ → ℝ := fun s => (-1:ℝ)^(p*(p-1)/2)*wronskian (psi (2*q)) p s
  have hf : Continuous f := continuous_signed_psi_wronskian_secondOrder (2*q) p
  have hpos : 0 < f T := hL p hp₁ hrank T (ht.trans htt) hTscale.ge
  by_contra hn
  have hneg : f t ≤ 0 := le_of_not_gt hn
  have hzero : (0:ℝ) ∈ Icc (f t) (f T) := ⟨hneg,hpos.le⟩
  obtain ⟨s,hs,hs₀⟩ := intermediate_value_Icc htt hf.continuousOn hzero
  have hNZ := hN p hp hqP s (ht.trans hs.1)
    (hπ.trans (hmono.monotone hs.1)) ((hmono.monotone hs.2).trans_eq hTscale)
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hNZ) hs₀


/-- Conditional terminal bridge for §10; the missing input is the actual
cubic-radius nonvanishing construction, not a new sign axiom. -/
theorem eventually_secondOrder_deficit_of_nonzero_windows
    (hN : ∀ δ : ℝ, 0 < δ → ComplexWindowNonzeroSecondOrder1400 δ)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop,
      2 * (r : ℝ) / (Real.log (r : ℝ) - Real.log (Real.log (r : ℝ)) +
        1 - Real.log Real.pi + η) ≤
      2 * (r : ℝ) - ((kernelIntegrationOrder r).toNat : ℝ) :=
  eventually_kernelIntegrationOrder_deficit_second_order_of_sign_windows
    (fun δ hδ => eventually_secondOrder_sign_window_of_nonzero (hN δ hδ)) η hη

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.eventually_secondOrder_window_rank_cap
#print axioms Nuttall.DeficitI.eventually_secondOrder_sign_window_of_nonzero
#print axioms Nuttall.DeficitI.eventually_secondOrder_deficit_of_nonzero_windows
