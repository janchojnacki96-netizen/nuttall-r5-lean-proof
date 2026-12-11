import Nuttall.DeficitIComplexReduction
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-! The final sign step for the first-order deficit bound is purely
real: the physical Wronskian cannot cross zero before its positive
large-X anchor. No quantitative determinant lower bound, nor signs
of adjacent orders in the complex window, are assumed. -/

noncomputable section

namespace Nuttall.DeficitI

open Filter Set
open scoped Topology

set_option autoImplicit false

/-- The same actual determinant and window as `ComplexRegionInput`,
but only with the nonvanishing conclusion needed from D9. -/
def ComplexRegionNonzeroInput (A₀ k : ℝ) : Prop :=
  ∀ᶠ q : ℕ in atTop,
    ∀ p : ℕ, q < p →
      p ≤ q + ⌊k*(q:ℝ)/Real.log q⌋₊ →
      ∀ t : ℝ, 0 ≤ t →
        Real.pi ≤ thetaScale t →
        thetaScale t ≤ A₀*(q:ℝ) →
          wronskian (psi (2*q)) p t ≠ 0

/-- Determinant continuity uses the verified smoothness of the
literal `psi m`, not continuity of a replacement determinant. -/
theorem signed_psi_wronskian_continuous (m p : ℕ) :
    Continuous (fun t : ℝ =>
      (-1:ℝ)^(p*(p-1)/2) * wronskian (psi m) p t) := by
  have hM : Continuous (fun t : ℝ =>
      Matrix.of (fun i j : Fin p => iteratedDeriv (i.val+j.val) (psi m) t)) := by
    apply continuous_matrix
    intro i j
    change Continuous (iteratedDeriv (i.val+j.val) (psi m))
    exact ContDiff.continuous_iteratedDeriv (i.val+j.val) (contDiff_psi m) (by simp)
  exact continuous_const.mul hM.matrix_det

/-- Positivity at the exact right endpoint, together with
nonvanishing on the closed window, fills A's signed input. -/
theorem complexRegionInput_of_nonzero
    {A₀ k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hLarge : LargeRegionInput A₀) (hNZ : ComplexRegionNonzeroInput A₀ k) :
    ComplexRegionInput A₀ k := by
  unfold LargeRegionInput at hLarge
  unfold ComplexRegionNonzeroInput at hNZ
  unfold ComplexRegionInput
  filter_upwards [eventually_window_rank_bound hk0 hk1, hLarge, hNZ]
    with q hRank hLarge_q hNZ_q
  intro p hqp hpr t ht hπ hXt
  let X := A₀*(q:ℝ)
  let tA := Real.log (X/Real.pi)/4
  have hX : 0 < X := Real.pi_pos.trans_le (hπ.trans hXt)
  have hAnchor : thetaScale tA = X := by
    unfold thetaScale tA
    have hFour : (4:ℝ)*(Real.log (X/Real.pi)/4) = Real.log (X/Real.pi) := by ring
    rw [hFour, Real.exp_log (div_pos hX Real.pi_pos)]
    field_simp [Real.pi_pos.ne'] <;> ring
  have hMono : StrictMono thetaScale := by
    intro x y hxy
    unfold thetaScale
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith only [hxy])) Real.pi_pos
  have hta : t ≤ tA := by
    by_contra! H
    have hBad := hMono H
    rw [hAnchor] at hBad
    exact (not_lt_of_ge hXt) hBad
  let f : ℝ → ℝ := fun x => (-1:ℝ)^(p*(p-1)/2) * wronskian (psi (2*q)) p x
  have hf : Continuous f := signed_psi_wronskian_continuous _ _
  have hfA : 0 < f tA := by
    have hp : 1 ≤ p := by omega
    have hpq : 3*p ≤ 4*q := (Nat.mul_le_mul_left 3 hpr).trans hRank
    exact hLarge_q p hp hpq tA (ht.trans hta) hAnchor.ge
  have hN (x : ℝ) (hx : x ∈ Icc t tA) : f x ≠ 0 := by
    have hxπ : Real.pi ≤ thetaScale x := hπ.trans (hMono.monotone hx.1)
    have hxA : thetaScale x ≤ X := by
      calc
        thetaScale x ≤ thetaScale tA := hMono.monotone hx.2
        _ = X := hAnchor
    have hW := hNZ_q p hqp hpr x (ht.trans hx.1) hxπ hxA
    exact mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) hW
  change 0 < f t
  by_contra! hbad
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hta hf.continuousOn
    (show (0:ℝ) ∈ Icc (f t) (f tA) from ⟨hbad, hfA.le⟩)
  exact hN x hx hfx

/-- The exact nonvanishing input is sufficient for the original
public first-order deficit conclusion via the existing A bridge. -/
theorem eventually_deficit_lower_of_complex1400_nonzero
    (hNZ : ∀ k : ℝ, 0 < k → k < 1 → ComplexRegionNonzeroInput 1400 k)
    (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∀ᶠ r : ℕ in atTop,
      c*(r:ℝ)/Real.log (r:ℝ) ≤
        2*(r:ℝ) - (kernelIntegrationOrder r).toNat :=
  eventually_deficit_lower_of_complex_1400
    (fun k hk hk₁ => complexRegionInput_of_nonzero hk.le hk₁.le large_region_1400 (hNZ k hk hk₁))
    c hc hc2

end Nuttall.DeficitI
