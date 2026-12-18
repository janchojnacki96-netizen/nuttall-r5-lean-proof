import Nuttall.DeficitIICDPhysicalSzegoErrorScale

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound SzegoRegularizedTrace
open scoped Topology ComplexConjugate
noncomputable section
set_option autoImplicit false

/-- On the physical tuning range the two actual value replacements
are uniformly little-o of the central epsilon squared, with fixed
source and root caps. This leaves the derivative and full determinant
estimates separate. -/
theorem eventually_c215_physical_szego_pair_littleO
    (t₀ M B δ Lχ J η : ℝ)
    (hM : 0 ≤ M) (hB : 0 < B) (hδ : 0 < δ)
    (hLχ : 0 ≤ Lχ) (hJ : 0 ≤ J) (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (e lam : ℝ),
      let e₀ := tempoPhysicalEps q hq t₀
      let d := 4*(q:ℝ)*e
      |e-e₀| ≤ (M+1)*e₀^3 →
      |lam-(1+e₀*tempoA16CentralU e₀)| ≤ 10/(q:ℝ) →
      ∀ (S : TempoA16Saddle e lam) (z : ℂ),
        (7/16:ℝ)*‖z‖ ≤ ‖((B*e:ℝ):ℂ)‖ →
        z*tempoSaddleH S.a S.b S.u S.h S.R e (z^2) = ((B*e:ℝ):ℂ) →
        ∀ {χ χ' : ℝ → ℝ},
          144 ≤ d*δ →
          ContinuousOn χ (Icc (-S.b) S.b) →
          (∀ y ∈ Ioo (-S.b) S.b, S.a < χ y) →
          ContinuousOn χ' (Ioo (-S.b) S.b) →
          (∀ y ∈ Ioo (-S.b) S.b, |χ' y| ≤ Lχ) →
          (∀ y ∈ Icc (-S.b) S.b, δ ≤ ‖cartPoint (χ y) y‖ ∧
            -‖cartPoint (χ y) y‖/2 ≤ χ y) →
          let w := c18W S.a S.b z
          let E := szegoExponent S.a S.b χ χ' (firstModeLog d)
          let E₀ := szegoExponent S.a S.b χ χ' (fun v => (7/4:ℂ)*Complex.log v)
          ∀ x : ℂ, x=w ∨ x=conj w → ‖curvedRoot S.a S.b χ x‖ ≤ J →
            ‖E x-E₀ x‖ < η*e₀^2 := by
  let σ := min (1:ℝ) (1/(2*(M+1)))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  filter_upwards [
    eventually_c212_physical_saddle_szego_pair t₀ M B hM hB,
    eventually_c213_physical_szego_error_scale t₀ B δ Lχ J η hB hδ hLχ hJ hη,
    eventually_tempo_physicalEps_small t₀ hσ] with q H₁ H₂ H₃
  intro hq e lam e₀ d hWin hRank S z hz hstat χ χ' hLarge hcont hχ hc hder hsource w E E₀ x hx hRoot
  have he₀ : 0 < e₀ := tempo_physicalEps_pos q hq t₀
  have hsmall : e₀ < σ := H₃ hq
  have hOne : e₀ ≤ 1 := hsmall.le.trans (min_le_left _ _)
  have hInv : e₀ ≤ 1/(2*(M+1)) := hsmall.le.trans (min_le_right _ _)
  have hE₂ : e₀^2 ≤ e₀ := by nlinarith only [mul_nonneg he₀.le (sub_nonneg.mpr hOne)]
  have hL : (M+1)*e₀ ≤ 1/2 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2*(M+1))).mp hInv
    nlinarith only [H]
  have hC : (M+1)*e₀^3 ≤ e₀/2 := by
    have H := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hE₂ (by positivity : 0 ≤ M+1)).trans hL) he₀.le
    nlinarith only [H]
  have he : e₀/2 ≤ e := by linarith only [(abs_le.mp hWin).1,hC]
  have he' : 0 < e := (half_pos he₀).trans_le he
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := by dsimp [d]; positivity
  have hValue := H₁ hq e lam hWin hRank S z hz hstat (d := d) (δ := δ) (Lχ := Lχ)
    (J := J) (χ := χ) (χ' := χ') hd hδ hLχ hLarge hcont hχ hc hder hsource x hx hRoot
  exact hValue.trans_lt (H₂ hq e he)

end
end Nuttall.DeficitII
