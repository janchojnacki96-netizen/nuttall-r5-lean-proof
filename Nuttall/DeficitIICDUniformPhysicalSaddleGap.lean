import Nuttall.DeficitIICDActualSzegoPair
import Nuttall.DeficitIICDPhysicalStationaryRootQuadratic

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation
open scoped Topology ComplexConjugate
noncomputable section
set_option autoImplicit false

/-- Uniform access to the half-gap disk for both physical nodes
throughout the §9 tuning region, for the supplied stationary
solution of each rank. -/
theorem eventually_c211_physical_saddle_height_pair
    (t₀ M B : ℝ) (hM : 0 ≤ M) (hB : 0 < B) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (e lam : ℝ),
      let e₀ := tempoPhysicalEps q hq t₀
      |e-e₀| ≤ (M+1)*e₀^3 →
      |lam-(1+e₀*tempoA16CentralU e₀)| ≤ 10/(q:ℝ) →
      ∀ (S : TempoA16Saddle e lam) (z : ℂ),
        (7/16:ℝ)*‖z‖ ≤ ‖((B*e:ℝ):ℂ)‖ →
        z*tempoSaddleH S.a S.b S.u S.h S.R e (z^2) = ((B*e:ℝ):ℂ) →
        let w := c18W S.a S.b z
        let r := B^2*e^2/4
        0 < r ∧ S.b+2*r ≤ |w.im| ∧ S.b+2*r ≤ |(conj w).im| := by
  obtain ⟨L,hL,hRoot⟩ := eventually_c210_physical_stationary_root_quadratic t₀ M B hM hB
  obtain ⟨C,hC,N,hN,J,hJ,hRad⟩ := d31_physical_radial_estimates t₀ M B hM hB
  let Z := L*(2*B+L)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let σ := min (1/2:ℝ) (min (1/(2*(M+1))) (B^2/(4*(Z+1))))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  filter_upwards [hRoot,hRad,eventually_tempo_physicalEps_small t₀ hσ] with q H₁ H₂ H₃
  intro hq e lam e₀ hWin hRank S z hz hstat
  obtain ⟨he,he₁,_,_⟩ := H₂ hq e lam hWin hRank
  have he₀ : 0 < e₀ := tempo_physicalEps_pos q hq t₀
  have hs : e₀ < σ := H₃ hq
  have h01 : e₀ ≤ 1 := by
    have H := hs.le.trans (min_le_left (1/2:ℝ) _)
    linarith
  have h02 : e₀^2 ≤ e₀ := by nlinarith only [mul_nonneg he₀.le (sub_nonneg.mpr h01)]
  have hm : (M+1)*e₀ ≤ 1/2 := by
    have hσm : σ ≤ 1/(2*(M+1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h := (le_div_iff₀ (by positivity : 0 < 2*(M+1))).mp (hs.le.trans hσm)
    nlinarith only [h]
  have hScale : (M+1)*e₀^3 ≤ e₀ := by
    have h' := (mul_le_mul_of_nonneg_left h02 (by positivity : 0 ≤ M+1)).trans hm
    have h := mul_le_mul_of_nonneg_right h' he₀.le
    nlinarith only [h,he₀.le]
  have hUp : e ≤ 2*e₀ := by linarith only [(abs_le.mp hWin).2,hScale]
  have hCut : Z*e ≤ B^2/2 := by
    have hσz : σ ≤ B^2/(4*(Z+1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : 0 < 4*(Z+1))).mp (hs.le.trans hσz)
    have h' := mul_le_mul_of_nonneg_left hUp hZ
    nlinarith only [h,h',he₀.le]
  exact c209_actual_saddle_height_pair S z he he₁ hB hL.le
    (H₁ hq e lam hWin hRank S z hz hstat) hCut

end
end Nuttall.DeficitII
