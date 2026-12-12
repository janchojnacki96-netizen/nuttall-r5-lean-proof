import Nuttall.DeficitIRegionCoverage
import Mathlib.Tactic

/-!
Use the literal determinant labels in A's `ComplexRegionInput 1400 k`
as real parameters in the B42 window. No sign conclusion, saddle
equation, or Mellin representation is assumed or asserted here.
-/
namespace Nuttall.DeficitI

open Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- The actual complex window supplies B42's real input bounds.
A preexisting natural cutoff n (for example B42's) is retained.
The cap λ≤4/3 reuses A's verified eventual rank estimate. The
identity qλ=p records the same polynomial degree for later use. -/
theorem eventually_complex1400_mellin_labels {k : ℝ}
    (hk : 0<k) (hk₁ : k<1) (n : ℕ) :
    ∀ᶠ q : ℕ in atTop,
      n≤q ∧
      ∀ p : ℕ, q<p → p≤q+⌊k*(q:ℝ)/Real.log q⌋₊ →
        ∀ t : ℝ, 0≤t → thetaScale t≤(1400:ℝ)*(q:ℝ) →
          let X := thetaScale t
          let lam := (p:ℝ)/(q:ℝ)
          0<q ∧ 0<Real.log (q:ℝ) ∧
          0<X ∧ X=Real.pi*Real.exp (4*t) ∧ Real.pi≤X ∧ X≤(1400:ℝ)*(q:ℝ) ∧
          (1/2:ℝ)≤lam ∧ lam≤1+k/Real.log (q:ℝ) ∧ lam≤4/3 ∧
          (q:ℝ)*lam=(p:ℝ) := by
  filter_upwards [eventually_ge_atTop n, eventually_gt_atTop (1:ℕ),
    eventually_window_rank_bound hk.le hk₁.le] with q hnq hq₁ hcap
  refine ⟨hnq,?_⟩
  intro p hqp hpr t ht hXU
  have hq : 0<q := (show (0:ℕ)<1 by decide).trans hq₁
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hq1R : (1:ℝ)<(q:ℝ) := by exact_mod_cast hq₁
  have hl : 0<Real.log (q:ℝ) := Real.log_pos hq1R
  have hqpR : (q:ℝ)<(p:ℝ) := by exact_mod_cast hqp
  have hprR : (p:ℝ)≤(q:ℝ)+(⌊k*(q:ℝ)/Real.log q⌋₊:ℝ) := by exact_mod_cast hpr
  have hf : (⌊k*(q:ℝ)/Real.log q⌋₊:ℝ)≤k*(q:ℝ)/Real.log q :=
    Nat.floor_le (div_nonneg (mul_nonneg hk.le hqR.le) hl.le)
  have hbound : (p:ℝ)/(q:ℝ)≤1+k/Real.log (q:ℝ) := by
    apply (div_le_iff₀ hqR).2
    calc
      (p:ℝ) ≤ (q:ℝ)+(⌊k*(q:ℝ)/Real.log q⌋₊:ℝ) := hprR
      _ ≤ (q:ℝ)+k*(q:ℝ)/Real.log q := add_le_add (le_refl (q:ℝ)) hf
      _ = (1+k/Real.log (q:ℝ))*(q:ℝ) := by ring
  have hlow : (1/2:ℝ)≤(p:ℝ)/(q:ℝ) :=
    (le_div_iff₀ hqR).2 (by linarith only [hqpR,hqR])
  have h3 : 3*p≤4*q := (Nat.mul_le_mul_left 3 hpr).trans hcap
  have h3R : (3:ℝ)*(p:ℝ)≤4*(q:ℝ) := by exact_mod_cast h3
  have hLam₄ : (p:ℝ)/(q:ℝ)≤(4/3:ℝ) :=
    (div_le_iff₀ hqR).2 (by linarith only [h3R])
  have hDegree : (q:ℝ)*((p:ℝ)/(q:ℝ))=(p:ℝ) := by
    field_simp [hqR.ne'] <;> ring
  have hπ : Real.pi≤thetaScale t := by
    unfold thetaScale
    exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp (by linarith only [ht]))
  exact ⟨hq,hl,Real.pi_pos.trans_le hπ,rfl,hπ,hXU,hlow,hbound,hLam₄,hDegree⟩

end

#print axioms Nuttall.DeficitI.eventually_complex1400_mellin_labels

end Nuttall.DeficitI
