import Nuttall.PhiOscillationContourBound

namespace Nuttall

open Complex MeasureTheory Set

/-- A pointwise phase margin on any measurable subset of the principal
angular interval controls its entire contribution. -/
theorem norm_phiOscillationAngularIntegral_le (k : ℕ) {a ρ H : ℝ} {K : Set ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hK : K ⊆ Icc (-Real.pi) Real.pi)
    (hH : ∀ θ ∈ K, -a*(exp (circleMap 0 ρ θ)).re ≤ H) :
    ‖∫ θ in K, phiOscillationIntegrand (((k:ℝ)*a:ℝ):ℂ) (circleMap 0 ρ θ) /
        (circleMap 0 ρ θ)^k‖ ≤
      (2*Real.pi)*((2*((k:ℝ)*a)^2*Real.exp (9*ρ/4)+
        3*((k:ℝ)*a)*Real.exp (5*ρ/4))*Real.exp ((k:ℝ)*H)/ρ^k) := by
  let M := (2*((k:ℝ)*a)^2*Real.exp (9*ρ/4)+3*((k:ℝ)*a)*Real.exp (5*ρ/4))*
    Real.exp ((k:ℝ)*H)/ρ^k
  change _ ≤ (2*Real.pi)*M
  have hfin : volume K < ⊤ := (measure_mono hK).trans_lt isCompact_Icc.measure_lt_top
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcard : (volume K).toReal ≤ 2*Real.pi := by
    have h := ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne (measure_mono (μ := volume) hK)
    rw [Real.volume_Icc, show Real.pi - -Real.pi = 2*Real.pi by ring,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Real.pi)] at h
    exact h
  have h := norm_setIntegral_le_of_norm_le_const hfin (f := fun θ =>
      phiOscillationIntegrand (((k:ℝ)*a:ℝ):ℂ) (circleMap 0 ρ θ) / (circleMap 0 ρ θ)^k)
      (C := M) (fun θ hθ => by
    have hp : -(exp (circleMap 0 ρ θ)).re ≤ H/a :=
      (le_div_iff₀ ha).2 (by linarith only [hH θ hθ])
    have he : (k:ℝ)*a*(H/a) = (k:ℝ)*H := by field_simp
    simpa only [M, he] using norm_phiOscillationAngularIntegrand_le k
      (y := (k:ℝ)*a) (by positivity) hρ hp)
  exact h.trans (by rw [mul_comm M]; exact mul_le_mul_of_nonneg_right hcard hM)

#print axioms norm_phiOscillationAngularIntegral_le

end Nuttall
