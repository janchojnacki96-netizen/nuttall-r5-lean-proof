import Nuttall.DeficitIICDActualSzegoPair
import Nuttall.DeficitIISaddlePhysicalRadialEstimates

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The selected stationary root is within a uniform quadratic
error of Bε. Use its exact equation and the existing multiplier
bounds, without choosing a new nearby root. -/
theorem c210_stationary_root_quadratic
    {e B C N K : ℝ} {z : ℂ} {H : ℂ → ℂ}
    (he : 0 ≤ e) (he₁ : e ≤ 1) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hz : ‖z‖ ≤ K*e)
    (hC : ‖H 0-1‖ ≤ C*e)
    (hR : ‖H (z^2)-H 0‖ ≤ N*‖z^2‖)
    (hStat : z*H (z^2) = ((B*e:ℝ):ℂ)) :
    ‖z-((B*e:ℝ):ℂ)‖ ≤ (K*(C+N*K^2))*e^2 := by
  have he₂ : e^2 ≤ e := by nlinarith only [mul_nonneg he (sub_nonneg.mpr he₁)]
  have hs : ‖H (z^2)-H 0‖ ≤ (N*K^2)*e := by
    calc
      _ ≤ N*‖z^2‖ := hR
      _ ≤ N*(K*e)^2 := by
        rw [norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hN
      _ = (N*K^2)*e^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he₂ (by positivity)
  have hc : ‖H (z^2)-1‖ ≤ (C+N*K^2)*e := by
    rw [show H (z^2)-1=(H (z^2)-H 0)+(H 0-1) by ring]
    exact (norm_add_le _ _).trans ((add_le_add hs hC).trans_eq (by ring))
  rw [← hStat,show z-z*H (z^2)=-(z*(H (z^2)-1)) by ring,norm_neg,norm_mul]
  exact (mul_le_mul hz hc (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Uniform quadratic bound for the actual stationary root on
the §9 tuning window, using the existing physical radial estimates. -/
theorem eventually_c210_physical_stationary_root_quadratic
    (t₀ M B : ℝ) (hM : 0 ≤ M) (hB : 0 < B) :
    ∃ L > 0, ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (e lam : ℝ),
      let e₀ := tempoPhysicalEps q hq t₀
      |e-e₀| ≤ (M+1)*e₀^3 →
      |lam-(1+e₀*tempoA16CentralU e₀)| ≤ 10/(q:ℝ) →
      ∀ (S : TempoA16Saddle e lam) (z : ℂ),
        (7/16:ℝ)*‖z‖ ≤ ‖((B*e:ℝ):ℂ)‖ →
        z*tempoSaddleH S.a S.b S.u S.h S.R e (z^2) = ((B*e:ℝ):ℂ) →
        ‖z-((B*e:ℝ):ℂ)‖ ≤ L*e^2 := by
  obtain ⟨C,hC,N,hN,J,hJ,hRad⟩ := d31_physical_radial_estimates t₀ M B hM hB
  let K := 16*B/7
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*(C+N*K^2),by positivity,?_⟩
  filter_upwards [hRad] with q H
  intro hq e lam e₀ hclose hlam S z hz hstat
  obtain ⟨he,he₁,_,hAll⟩ := H hq e lam hclose hlam
  obtain ⟨hCenter,hDiff,_,_,_⟩ := hAll S z hz
  have hzK : ‖z‖ ≤ K*e := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hB he)] at hz
    dsimp [K]
    linarith only [hz]
  exact c210_stationary_root_quadratic he.le he₁ hN.le hK.le hzK hCenter hDiff hstat

end
end Nuttall.DeficitII
