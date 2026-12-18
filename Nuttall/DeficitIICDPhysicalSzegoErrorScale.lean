import Nuttall.DeficitIICDUniformPhysicalSzegoPair
import Nuttall.DeficitIISaddleRemainderScaleAsymptotic

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- At the literal Mellin scale d = 4qε and half-gap radius
r = B²ε²/4, the C212 value bound is uniformly o(ε₀²).
This controls only this replacement, not the full determinant. -/
theorem eventually_c213_physical_szego_error_scale
    (t₀ B δ Lχ J η : ℝ)
    (hB : 0 < B) (hδ : 0 < δ) (hLχ : 0 ≤ Lχ)
    (hJ : 0 ≤ J) (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      let e₀ := tempoPhysicalEps q hq t₀
      ∀ e : ℝ, e₀/2 ≤ e →
        let d := 4*(q:ℝ)*e
        let r := B^2*e^2/4
        J*(55*(Lχ+1)/(d*δ*r)) < η*e₀^2 := by
  let K := J*55*(Lχ+1)/(δ*B^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK₁ : 0 < K+1 := by linarith
  filter_upwards [eventually_d85_physical_saddle_scale_small t₀
    (div_pos hη hK₁)] with q H
  intro hq e₀ e he d r
  have he₀ : 0 < e₀ := tempo_physicalEps_pos q hq t₀
  have he' : 0 < e := (half_pos he₀).trans_le he
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hq₁ : 1 ≤ (q:ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)
  have hScale : 0 < c13Scale (q:ℝ) := c13_scale_pos hq'
  have hScale₁ : c13Scale (q:ℝ) ≤ 1 := by
    unfold c13Scale
    calc
      _ ≤ (q:ℝ)^(0:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq₁ (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hInv : 1/(q:ℝ) ≤ c13Scale (q:ℝ) := by
    apply (div_le_iff₀ hq').mpr
    have hId := c13_scale_identity hq'
    have hPow₄ : (c13Scale (q:ℝ))^4 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hScale.le hScale₁ 4
    have hPow : (c13Scale (q:ℝ))^5 ≤ c13Scale (q:ℝ) := by
      calc
        _ = (c13Scale (q:ℝ))^4 * c13Scale (q:ℝ) := by ring
        _ ≤ 1 * c13Scale (q:ℝ) := mul_le_mul_of_nonneg_right hPow₄ hScale.le
        _ = _ := one_mul _
    rw [← hId, mul_comm (c13Scale (q:ℝ)) (q:ℝ)]
    exact mul_le_mul_of_nonneg_left hPow hq'.le
  have hDen : 0 < e^3*e₀^2 := by positivity
  have hE : J*(55*(Lχ+1)/(d*δ*r))/e₀^2 =
      K*((1/(q:ℝ))/(e^3*e₀^2)) := by
    dsimp [d,r,K]
    field_simp [hB.ne',hδ.ne',he'.ne',he₀.ne',hq'.ne'] <;> ring
  apply (div_lt_iff₀ (sq_pos_of_pos he₀)).mp
  rw [hE]
  have hsmall := H hq e he
  have hb : (K+1)*(c13Scale (q:ℝ)/(e^3*e₀^2)) < η := by
    linarith only [(lt_div_iff₀ hK₁).mp hsmall]
  exact ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hInv hDen.le) hK).trans
    (mul_le_mul_of_nonneg_right (by linarith : K ≤ K+1) (by positivity))).trans_lt hb

end
end Nuttall.DeficitII
