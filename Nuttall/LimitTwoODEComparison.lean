import Mathlib.Analysis.ODE.Gronwall

/-! Reversed-time Grönwall comparison for the constant-coefficient
obstruction in §2. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trajectory whose speed is bounded by K times its norm cannot have a
nonzero value at T and still decay at a faster exponential rate. -/
theorem eq_zero_of_faster_decay {T K B C : ℝ} (hBK : K < B)
    (v v' : ℝ → E) (hd : ∀ t ≥ T, HasDerivAt v (v' t) t)
    (hbound : ∀ t ≥ T, ‖v' t‖ ≤ K * ‖v t‖)
    (hdecay : ∀ t ≥ T, ‖v t‖ ≤ C * Real.exp ((-B) * t)) :
    v T = 0 := by
  have hcomp (U : ℝ) (hU : T ≤ U) : ‖v T‖ ≤ ‖v U‖ * Real.exp (K*(U-T)) := by
    let w : ℝ → E := fun s => v (U-s)
    have hwd (s : ℝ) (hs : s ∈ Icc 0 (U-T)) : HasDerivAt w (-v' (U-s)) s := by
      have h := (hd (U-s) (by linarith [hs.2])).scomp s
        ((hasDerivAt_const s U).sub (hasDerivAt_id s))
      simpa [w, Function.comp_def] using h
    have hc : ContinuousOn w (Icc 0 (U-T)) :=
      fun s hs => (hwd s hs).continuousAt.continuousWithinAt
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le hc
      (f' := fun s => -v' (U-s))
      (fun s hs => (hwd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (δ := ‖v U‖) (K := K) (ε := 0)
      (by simp [w])
      (fun s hs => by simpa [w] using hbound (U-s) (by linarith [hs.2]))
      (U-T) ⟨sub_nonneg.mpr hU, le_rfl⟩
    rw [gronwallBound_ε0] at hg
    simpa [w] using hg
  have hev : ∀ᶠ U in atTop, ‖v T‖ ≤ (C * Real.exp (-(K*T))) * Real.exp (-((B-K)*U)) := by
    filter_upwards [eventually_ge_atTop T] with U hU
    calc
      _ ≤ ‖v U‖ * Real.exp (K*(U-T)) := hcomp U hU
      _ ≤ (C * Real.exp ((-B)*U)) * Real.exp (K*(U-T)) :=
        mul_le_mul_of_nonneg_right (hdecay U hU) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hlim : Tendsto (fun U : ℝ => (C * Real.exp (-(K*T))) * Real.exp (-((B-K)*U)))
      atTop (𝓝 0) := by
    have hs := tendsto_id.const_mul_atTop (sub_pos.mpr hBK)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hs).const_mul (C * Real.exp (-(K*T)))
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim hev)

#print axioms eq_zero_of_faster_decay

end Nuttall.LimitTwo
