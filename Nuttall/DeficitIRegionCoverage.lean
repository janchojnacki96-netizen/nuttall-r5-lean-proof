import Nuttall.DeficitIReduction
import Nuttall.ShiftRelativeTailProof

namespace Nuttall.DeficitI

open Filter
open scoped Topology

/-- The subcritical rank window eventually lies
within the large-X rank range 3*p ≤ 4*q. -/
theorem eventually_window_rank_bound
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ∀ᶠ q : ℕ in atTop,
      3 * (q + ⌊k*(q:ℝ)/Real.log q⌋₊) ≤ 4*q := by
  have hlog :
      Tendsto (fun q : ℕ => Real.log (q:ℝ))
        atTop atTop :=
    Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop

  filter_upwards
    [hlog.eventually (eventually_ge_atTop (3:ℝ))]
    with q hq

  have hl : 0 < Real.log (q:ℝ) := by
    linarith

  have hfloor :
      (⌊k*(q:ℝ)/Real.log q⌋₊ : ℝ) ≤
        (q:ℝ)/3 := by
    calc
      _ ≤ k*(q:ℝ)/Real.log q :=
        Nat.floor_le
          (div_nonneg
            (mul_nonneg hk0 (Nat.cast_nonneg _))
            hl.le)
      _ ≤ (q:ℝ)/Real.log q := by
        apply div_le_div_of_nonneg_right _ hl.le
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hk1
            (Nat.cast_nonneg q)
      _ ≤ (q:ℝ)/3 :=
        div_le_div_of_nonneg_left
          (Nat.cast_nonneg q)
          (by norm_num) hq

  have hnat :
      3 * ⌊k*(q:ℝ)/Real.log q⌋₊ ≤ q := by
    exact_mod_cast
      (show (3:ℝ) *
          (⌊k*(q:ℝ)/Real.log q⌋₊ : ℝ) ≤
            (q:ℝ) by
        linarith only [hfloor])

  omega

/-- D2-LARGE: explicit analytic input.
No assertion that this input has been discharged. -/
def LargeRegionInput (A₀ : ℝ) : Prop :=
  ∀ᶠ q : ℕ in atTop,
    ∀ p : ℕ, 1 ≤ p → 3*p ≤ 4*q →
      ∀ t : ℝ, 0 ≤ t →
        A₀*(q:ℝ) ≤ thetaScale t →
          0 < (-1:ℝ)^(p*(p-1)/2) *
            wronskian (psi (2*q)) p t

/-- The remaining complex region starts strictly
above q, since all ranks p ≤ q are already covered. -/
def ComplexRegionInput (A₀ k : ℝ) : Prop :=
  ∀ᶠ q : ℕ in atTop,
    ∀ p : ℕ, q < p →
      p ≤ q + ⌊k*(q:ℝ)/Real.log q⌋₊ →
      ∀ t : ℝ, 0 ≤ t →
        Real.pi ≤ thetaScale t →
        thetaScale t ≤ A₀*(q:ℝ) →
          0 < (-1:ℝ)^(p*(p-1)/2) *
            wronskian (psi (2*q)) p t

/-- Assemble the three regions in precisely the
window required by the verified D0 interface. -/
theorem eventually_sign_window_of_regions
    {A₀ k : ℝ}
    (hk0 : 0 < k)
    (hk1 : k < 1)
    (hlarge : LargeRegionInput A₀)
    (hcomplex : ComplexRegionInput A₀ k) :
    ∀ᶠ q : ℕ in atTop,
      signRegularWronskians (2*q)
        (q + ⌊k*(q:ℝ)/Real.log q⌋₊) := by

  unfold LargeRegionInput at hlarge
  unfold ComplexRegionInput at hcomplex

  filter_upwards
    [eventually_signRegularWronskians_two_mul,
      eventually_window_rank_bound hk0.le hk1.le,
      hlarge, hcomplex]
    with q hsmall hcap hL hC

  intro p hp hpr t ht

  by_cases hpq : p ≤ q
  · exact hsmall p hp hpq t ht

  · have hqp : q < p :=
      lt_of_not_ge hpq

    have hrank : 3*p ≤ 4*q :=
      (Nat.mul_le_mul_left 3 hpr).trans hcap

    by_cases hX : A₀*(q:ℝ) ≤ thetaScale t

    · exact hL p hp hrank t ht hX

    · have hpi : Real.pi ≤ thetaScale t := by
        unfold thetaScale
        exact le_mul_of_one_le_right
          Real.pi_pos.le
          (Real.one_le_exp (by linarith))

      have hupper :
          thetaScale t ≤ A₀*(q:ℝ) :=
        le_of_lt (lt_of_not_ge hX)

      exact hC p hqp hpr t ht hpi hupper

/-- All subcritical windows, with precisely the
quantifiers of the existing D0 final theorem. -/
theorem subcritical_sign_windows_of_regions
    {A₀ : ℝ}
    (hlarge : LargeRegionInput A₀)
    (hcomplex : ∀ k : ℝ, 0 < k → k < 1 →
      ComplexRegionInput A₀ k) :
    ∀ k : ℝ, 0 < k → k < 1 →
      ∀ᶠ q : ℕ in atTop,
        signRegularWronskians (2*q)
          (q + ⌊k*(q:ℝ)/Real.log q⌋₊) := by
  intro k hk0 hk1
  exact eventually_sign_window_of_regions
    hk0 hk1 hlarge (hcomplex k hk0 hk1)

/-- Final conditional deficit bound.
The floor interpolation is entirely delegated
to the already verified D0 theorem. -/
theorem eventually_deficit_lower_of_regions
    {A₀ : ℝ}
    (hlarge : LargeRegionInput A₀)
    (hcomplex : ∀ k : ℝ, 0 < k → k < 1 →
      ComplexRegionInput A₀ k)
    (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∀ᶠ r : ℕ in atTop,
      c*(r:ℝ)/Real.log (r:ℝ) ≤
        2*(r:ℝ) - (kernelIntegrationOrder r).toNat :=
  eventually_kernelIntegrationOrder_deficit_lower_of_subcritical
    (subcritical_sign_windows_of_regions hlarge hcomplex)
    c hc hc2


end Nuttall.DeficitI
