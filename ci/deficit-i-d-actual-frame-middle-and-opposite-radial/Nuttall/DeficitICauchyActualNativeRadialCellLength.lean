import Nuttall.DeficitICauchyActualNativeShortRadialSources

/-! The actual radial native cells have length O(ρ), not simply an
O(ρ⁻¹) count bound. Their chosen curvature cap contains a positive
explicit C₁ρ inverse term from the existing turn estimate; combining
that term with the shortness certificate yields the needed length
bound for both the true turn and the clipped continuation. -/

noncomputable section

open Set

namespace Nuttall.DeficitI

def d8LensNativeCellInverseScale (dlo dhi C₁ : ℝ) : ℝ :=
  2*((8/9:ℝ)*dlo)⁻¹*134 / ((((7/8:ℝ)*dhi⁻¹)^2)*C₁)

theorem d8LensNativeCellInverseScale_pos {dlo dhi C₁ : ℝ}
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hC : 0 < C₁) :
    0 < d8LensNativeCellInverseScale dlo dhi C₁ := by
  unfold d8LensNativeCellInverseScale
  positivity

theorem d8LensNativeCellInverseScale_le_curvature_mul_radius
    {dlo dhi K ρ C₁ : ℝ} (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hC : 0 < C₁) :
    d8LensNativeCellInverseScale dlo dhi C₁ ≤ d8LensSubdivisionCurvature dlo dhi K ρ C₁*ρ := by
  let u := ((8/9:ℝ)*dlo)⁻¹
  let m := (7/8:ℝ)*dhi⁻¹
  let a := (K / (((8/9:ℝ)*dlo)^3))*11^2
  have hm : 0 < m := by dsimp only [m]; positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hEq : d8LensNativeCellInverseScale dlo dhi C₁ =
      (2*(u*(134/(C₁*ρ)))/m^2)*ρ := by
    change 2*u*134/(m^2*C₁) = (2*(u*(134/(C₁*ρ)))/m^2)*ρ
    field_simp [hm.ne',hC.ne',hρ.ne'] <;> ring
  have hb := add_le_add_right ha (u*(134/(C₁*ρ)))
  rw [hEq]
  change (2*(u*(134/(C₁*ρ)))/m^2)*ρ ≤ (2*(a+u*(134/(C₁*ρ)))/m^2)*ρ
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by simpa only [zero_add] using hb) (by norm_num)) (sq_nonneg m)) hρ.le

/-- Literal length of every cell selected by the already checked
native radial constructor, suitable for mixed compact/ray or
separated-pair quantitative estimates. -/
theorem D8NativeShortSubdivision.radial_length_le_scale
    {γ v : ℝ → ℂ} {dlo dhi K ρ C₁ L : ℝ}
    (R : D8NativeShortSubdivision γ v (d8LensSubdivisionCurvature dlo dhi K ρ C₁) L)
    (i : Fin (cauchyArcSubdivision_count (d8LensSubdivisionCurvature dlo dhi K ρ C₁) L))
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hK : 0 ≤ K) (hρ : 0 < ρ) (hC : 0 < C₁) :
    cauchyArcSubdivision_length (d8LensSubdivisionCurvature dlo dhi K ρ C₁) L ≤
      ρ/(d8LensNativeCellInverseScale dlo dhi C₁) := by
  let κ := d8LensSubdivisionCurvature dlo dhi K ρ C₁
  let ℓ := cauchyArcSubdivision_length κ L
  let k := d8LensNativeCellInverseScale dlo dhi C₁
  have hk : 0 < k := d8LensNativeCellInverseScale_pos hdlo hdhi hC
  have hkρ : k ≤ κ*ρ := d8LensNativeCellInverseScale_le_curvature_mul_radius hdlo hdhi hK hρ hC
  have hC' := R.shortData i
  change ℓ ≤ ρ/k
  apply (le_div_iff₀ hk).2
  calc
    ℓ*k ≤ ℓ*(κ*ρ) := mul_le_mul_of_nonneg_left hkρ hC'.length_nonneg
    _ = (κ*ℓ)*ρ := by ring
    _ ≤ 1*ρ := mul_le_mul_of_nonneg_right hC'.short hρ.le
    _ = ρ := one_mul _

end Nuttall.DeficitI
