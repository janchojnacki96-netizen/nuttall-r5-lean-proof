import Nuttall.DeficitIISaddleRemainderScaleAsymptotic

namespace Nuttall.DeficitII

open Filter

/-- The actual local complex action remainder budget is uniformly smaller
than any positive multiple of epsilon-zero squared. -/
theorem eventually_d86_physical_taylor_budget
    (t₀ : ℝ) {B M A η : ℝ}
    (hB : 0 < B) (hM : 0 ≤ M) (hA : 0 ≤ A) (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      let e₀ := tempoPhysicalEps q hq t₀
      ∀ e : ℝ, e₀/2 ≤ e →
        (2*((M*(A+B)+B)*e)/(tempoSaddleWindowRadius B e)^2) *
          (q:ℝ)^(-1/5:ℝ) < η*e₀^2 := by
  let C := 2048*(M*(A+B)+B)/B^4
  have hC : 0 < C := by
    unfold C
    positivity
  filter_upwards [eventually_d85_physical_saddle_scale_small t₀
    (η:=η/C) (div_pos hη hC)] with q hqLarge
  intro hq e₀ e he
  have he₀ : 0 < e₀ := by
    change 0<1/tempoPhysicalW q hq t₀
    exact one_div_pos.mpr (tempo_physicalW_pos q hq t₀)
  have hE : 0 < e := (half_pos he₀).trans_le he
  have hq' := hqLarge hq e he
  change c13Scale (q:ℝ) / (e^3*e₀^2) < η/C at hq'
  have hOuter : C * (c13Scale (q:ℝ) / (e^3*e₀^2)) < η := by
    have hh := (lt_div_iff₀ hC).mp hq'
    simpa only [mul_comm] using hh
  rw [d84_saddle_window_remainder_scale hB hE]
  have hScale : (q:ℝ)^(-1/5:ℝ) = c13Scale (q:ℝ) := by
    unfold c13Scale
    congr 1 <;> ring
  rw [hScale]
  change C * (c13Scale (q:ℝ) / e^3) < η*e₀^2
  have hEq : C * (c13Scale (q:ℝ) / e^3) =
      (C*(c13Scale (q:ℝ)/(e^3*e₀^2)))*e₀^2 := by
    field_simp [hE.ne',he₀.ne'] <;> ring
  rw [hEq]
  exact mul_lt_mul_of_pos_right hOuter (pow_pos he₀ 2)

end Nuttall.DeficitII
