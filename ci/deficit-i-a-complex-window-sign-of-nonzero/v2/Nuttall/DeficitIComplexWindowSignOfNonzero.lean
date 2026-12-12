import Nuttall.DeficitIComplexReduction
import Nuttall.PsiSmoothness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Filter Set
open scoped Topology ContDiff

/-- Pointwise nonvanishing, but on the entire parameter window with a
single eventual rank threshold. No sign and no choice of a continuous
physical frame are part of this input. -/
def ComplexWindowNonzero1400 (k : ℝ) : Prop :=
  ∀ᶠ q : ℕ in atTop,
    ∀ p : ℕ, q < p → p ≤ q + ⌊k*(q:ℝ)/Real.log q⌋₊ →
      ∀ t : ℝ, 0 ≤ t → Real.pi ≤ thetaScale t →
        thetaScale t ≤ 1400*(q:ℝ) → wronskian (psi (2*q)) p t ≠ 0

private theorem continuous_signed_psi_wronskian (m p : ℕ) :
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

/-- Transfer the verified large-X sign across the closed overlap endpoint.
The exact eventual nonzero input still has to come from the physical D10
construction. -/
theorem complex_region_1400_of_eventually_nonzero_and_large {k : ℝ} (hk0 : 0<k) (hk1 : k<1)
    (hNonzero : ComplexWindowNonzero1400 k) (hLarge : LargeRegionInput 1400) :
    ComplexRegionInput 1400 k := by
  unfold ComplexWindowNonzero1400 at hNonzero
  unfold LargeRegionInput at hLarge
  unfold ComplexRegionInput
  filter_upwards [hNonzero,hLarge,eventually_window_rank_bound hk0.le hk1.le]
    with q hN hL hRank
  intro p hp hqP t ht hπ hT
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
  have hp₁ : 1 ≤ p := by omega
  have hrank : 3*p ≤ 4*q := (Nat.mul_le_mul_left 3 hqP).trans hRank
  let f : ℝ → ℝ := fun s => (-1:ℝ)^(p*(p-1)/2)*wronskian (psi (2*q)) p s
  have hf : Continuous f := continuous_signed_psi_wronskian (2*q) p
  have hpos : 0 < f T := hL p hp₁ hrank T (ht.trans htt) hTscale.ge
  by_contra hn
  have hneg : f t ≤ 0 := le_of_not_gt hn
  have hzero : (0:ℝ) ∈ Icc (f t) (f T) := ⟨hneg,hpos.le⟩
  obtain ⟨s,hs,hs₀⟩ := intermediate_value_Icc htt hf.continuousOn hzero
  have hNZ := hN p hp hqP s (ht.trans hs.1)
    (hπ.trans (hmono.monotone hs.1)) ((hmono.monotone hs.2).trans_eq hTscale)
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hNZ) hs₀

/-- Specialization retaining the existing literature dependency of the large-X sign. -/
theorem complex_region_1400_of_eventually_nonzero {k : ℝ} (hk0 : 0<k) (hk1 : k<1)
    (hNonzero : ComplexWindowNonzero1400 k) : ComplexRegionInput 1400 k :=
  complex_region_1400_of_eventually_nonzero_and_large hk0 hk1 hNonzero large_region_1400

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.complex_region_1400_of_eventually_nonzero_and_large
#print axioms Nuttall.DeficitI.complex_region_1400_of_eventually_nonzero
