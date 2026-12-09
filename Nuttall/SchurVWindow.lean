import Nuttall.ThetaKnot
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace Nuttall

open Set

noncomputable def schurV (u : ℝ) : ℝ := 1/(2*u)^2

noncomputable def schurVLow (K : ℕ) : ℝ := 1/(Real.log ((K:ℝ)+1))^2
noncomputable def schurVHigh (K : ℕ) : ℝ := 1/(Real.log (K:ℝ))^2

/-- The active-theta convention gives the closed inverse-square window
used by the Schur certificate, including its endpoint limit. -/
theorem schurV_mem_window {K : ℕ} (hK : 2 ≤ K) {u : ℝ}
    (hu : 0 < u) (hactive : lastActiveTheta u = K) :
    schurV u ∈ Icc (schurVLow K) (schurVHigh K) := by
  have hK0 : 0 < K := by omega
  have hK1 : (1:ℝ) < (K:ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hlo : Real.log (K:ℝ) < 2*u := by
    have H := (thetaKnot_lt_iff K hK0 u).2
      ((le_lastActiveTheta_iff hK0 u).1 (by rw [hactive]))
    unfold thetaKnot at H
    linarith only [H]
  have hhi : 2*u ≤ Real.log ((K:ℝ)+1) := by
    have hnext : u ≤ thetaKnot (K+1) := by
      apply le_cutoff_of_lastActiveTheta_lt (K:=K+1) (by omega)
      unfold thetaKnot
      rw [show 2*(Real.log ((K+1:ℕ):ℝ)/2) = Real.log ((K+1:ℕ):ℝ) by ring,
        Real.exp_log (by positivity)]
    unfold thetaKnot at hnext
    push_cast at hnext
    linarith only [hnext]
  have hlog : 0 < Real.log (K:ℝ) := Real.log_pos hK1
  have h2u : 0 < 2*u := by positivity
  exact ⟨one_div_le_one_div_of_le (sq_pos_of_pos h2u) (pow_le_pow_left₀ h2u.le hhi 2),
    one_div_le_one_div_of_le (sq_pos_of_pos hlog) (pow_le_pow_left₀ hlog.le hlo.le 2)⟩

/-- The exact same v variable feeds both the bin score and the Legendre
argument, so their independently checked enclosures cover the same cells. -/
theorem thetaKnot_div_eq_log_mul_sqrt_schurV (n : ℕ) {u : ℝ} (hu : 0 < u) :
    thetaKnot n/u = Real.log (n:ℝ)*Real.sqrt (schurV u) := by
  unfold thetaKnot schurV
  rw [Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_sq (by positivity)]
  field_simp [hu.ne']

/-- The four closed affine cells used when a full active interval
does not satisfy the coarse Schur score. -/
noncomputable def schurVQuarter (a b : ℝ) (j : ℕ) : ℝ :=
  a+(b-a)*((j:ℝ)/4)

theorem schurV_exists_quarter {v a b : ℝ} (hv : v ∈ Icc a b) :
    ∃ j < 4, v ∈ Icc (schurVQuarter a b j) (schurVQuarter a b (j+1)) := by
  by_cases h₁ : v ≤ schurVQuarter a b 1
  · exact ⟨0,by decide,by simpa [schurVQuarter] using hv.1,h₁⟩
  by_cases h₂ : v ≤ schurVQuarter a b 2
  · exact ⟨1,by decide,(lt_of_not_ge h₁).le,h₂⟩
  by_cases h₃ : v ≤ schurVQuarter a b 3
  · exact ⟨2,by decide,(lt_of_not_ge h₂).le,h₃⟩
  refine ⟨3,by decide,(lt_of_not_ge h₃).le,?_⟩
  have H : schurVQuarter a b (3+1) = b := by norm_num [schurVQuarter]
  rw [H]
  exact hv.2

theorem thetaKnot_div_mem_of_schurV {n : ℕ} (hn : 1 ≤ n) {u a b : ℝ}
    (hu : 0 < u) (hv : schurV u ∈ Icc a b) :
    thetaKnot n/u ∈
      Icc (Real.log (n:ℝ)*Real.sqrt a) (Real.log (n:ℝ)*Real.sqrt b) := by
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [thetaKnot_div_eq_log_mul_sqrt_schurV n hu]
  exact ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv.1) hlog,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv.2) hlog⟩

theorem upper_u_of_schurV_lower {u a : ℝ}
    (hu : 0 < u) (ha : 0 < a) (hv : a ≤ schurV u) :
    u ≤ 1/(2*Real.sqrt a) := by
  have htmp : 1/(2*Real.sqrt (schurV u)) = u := by
    unfold schurV
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_sq (by positivity)]
    field_simp [hu.ne']
  rw [← htmp]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (by norm_num))

#print axioms schurV_mem_window
#print axioms thetaKnot_div_eq_log_mul_sqrt_schurV
#print axioms schurV_exists_quarter
#print axioms upper_u_of_schurV_lower

end Nuttall
