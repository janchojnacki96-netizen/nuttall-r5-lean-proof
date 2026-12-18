import Nuttall.DeficitIIFirstModeD10
import Nuttall.DeficitIIFirstModeSzego
import Nuttall.DeficitIMellinActualNormalizedRow
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter Bornology
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology BigOperators

noncomputable section

set_option autoImplicit false

/-- Algebraic polynomial growth for the
    original nonzero kernel coefficient. -/
private theorem firstMode_kernel_div_pow
    {p : ℕ} (hp : 0 < p)
    (c : Fin p → ℂ) {w : ℂ}
    (hw : 1 ≤ ‖w‖) :
    ‖(kernelPolynomial c).eval w/w^p‖ ≤
      (∑ j : Fin p, ‖c j‖)/‖w‖ := by

  let K := ∑ j : Fin p, ‖c j‖

  have hP :
      ‖(kernelPolynomial c).eval w‖ ≤
        K*‖w‖^(p-1) := by

    rw [kernelPolynomial_eval]

    calc
      _ ≤ ∑ j : Fin p, ‖c j*w^j.val‖ :=
        norm_sum_le _ _

      _ ≤ ∑ j : Fin p,
          ‖c j‖*‖w‖^(p-1) := by

        apply Finset.sum_le_sum
        intro j _

        rw [norm_mul,norm_pow]

        have hj : j.val ≤ p-1 := by
          have H := j.isLt
          omega

        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hw hj)
          (norm_nonneg _)

      _ = _ := by rw [Finset.sum_mul]

  have hwpos : 0 < ‖w‖ :=
    zero_lt_one.trans_le hw

  have hpow :
      ‖w‖^p = ‖w‖^(p-1)*‖w‖ := by

    simpa only
      [Nat.sub_add_cancel
        (Nat.succ_le_of_lt hp)]
      using pow_succ ‖w‖ (p-1)

  rw [norm_div,norm_pow]

  calc
    _ ≤ K*‖w‖^(p-1)/‖w‖^p :=
      div_le_div_of_nonneg_right hP (by positivity)

    _ = _ := by
      rw [hpow]
      field_simp [hwpos.ne'] <;> ring

/-- Signed D7 implies the correct homogeneous
    normalized decay, without PhaseData.a_nonneg
    or a moment determinant assumption. -/
theorem firstModeNormalizedRow_decay_signed
    {q p : ℕ} (hp : 0 < p)
    {a b u h R lam d ε Xr L : ℝ}
    {χ : ℝ → ℝ}
    (hu : 0 < u)
    (hh : 0 < h)
    (hb₂ : b^2 = 4*u*h)
    (hDegree : (q:ℝ)*lam = (p:ℝ))
    (D : SzegoData a b Xr L 1
      χ (deriv χ) (fun z : ℂ => z) univ)
    (c : Fin p → ℂ) (ell : ℂ)
    (hFar :
      ∃ RF KF : ℝ, 0 < RF ∧ 0 ≤ KF ∧
        ∀ w : ℂ, RF ≤ ‖w‖ →
          w ∉ range (physicalMomentPoint a b χ) →
          ‖firstModeY₂
            q p a b d ε χ c w‖
              ≤ KF/‖w‖^(p+1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ w : ℂ in cocompact ℂ,
        w ∉ range (physicalMomentPoint a b χ) →
        ‖(firstModeNormalizedRow
          q p a b u h R lam d ε χ c ell w).1‖
            ≤ C/‖w‖ ∧
        ‖(firstModeNormalizedRow
          q p a b u h R lam d ε χ c ell w).2‖
            ≤ C/‖w‖ := by

  obtain ⟨RF,KF,hRF,hKF,hF⟩ := hFar

  let E (w : ℂ) :=
    physicalMellinOuterExponential
      a b u h R lam ε (q:ℝ) χ ell w

  let H (w : ℂ) := E w/w^p

  let z :=
    Complex.exp (-((q:ℝ):ℂ)*(ell/2))

  let KP := ∑ j : Fin p, ‖c j‖

  let A := ‖z⁻¹‖+1
  let B := ‖z‖+1

  have hKP : 0 ≤ KP :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _

  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity

  have hz : z ≠ 0 := Complex.exp_ne_zero _

  have hH :
      Tendsto H (cocompact ℂ) (𝓝 z) :=
    physicalMellinOuterExponential_ratio_tendsto
      D.height_pos hu hh hb₂ hDegree
      D.graph_cont
      (fun y hy => (D.graph_value y hy).1)
      ell

  have hUpper :
      ∀ᶠ w : ℂ in cocompact ℂ,
        ‖H w-z‖ < 1 := by

    simpa only [Metric.mem_ball,dist_eq_norm]
      using hH.eventually
        (Metric.ball_mem_nhds z
          (by norm_num : (0:ℝ)<1))

  have hInv :
      ∀ᶠ w : ℂ in cocompact ℂ,
        ‖(H w)⁻¹-z⁻¹‖ < 1 := by

    simpa only [Metric.mem_ball,dist_eq_norm]
      using (hH.inv₀ hz).eventually
        (Metric.ball_mem_nhds z⁻¹
          (by norm_num : (0:ℝ)<1))

  have hLarge :
      ∀ᶠ w : ℂ in cocompact ℂ,
        max 1 RF ≤ ‖w‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop _

  refine ⟨KP*A+KF*B,by positivity,?_⟩

  filter_upwards [hLarge,hUpper,hInv]
    with w hw hU hI

  intro hoff

  have hw1 : 1 ≤ ‖w‖ :=
    (le_max_left _ _).trans hw

  have hwpos : 0 < ‖w‖ :=
    zero_lt_one.trans_le hw1

  have hw0 : w ≠ 0 :=
    norm_ne_zero_iff.mp hwpos.ne'

  have hE0 : E w ≠ 0 :=
    Complex.exp_ne_zero _

  have hHnorm : ‖H w‖ ≤ B := by
    have H₀ := norm_add_le (H w-z) z
    rw [sub_add_cancel] at H₀
    dsimp [B]
    linarith only [H₀,hU]

  have hHinv : ‖(H w)⁻¹‖ ≤ A := by
    have H₀ := norm_add_le
      ((H w)⁻¹-z⁻¹) z⁻¹
    rw [sub_add_cancel] at H₀
    dsimp [A]
    linarith only [H₀,hI]

  have hP := firstMode_kernel_div_pow hp c hw1

  let Y := firstModeY₂ q p a b d ε χ c w

  have hY :
      ‖Y‖ ≤ KF/‖w‖^(p+1) :=
    hF w ((le_max_right _ _).trans hw) hoff

  have hYpow : ‖Y*w^p‖ ≤ KF/‖w‖ := by
    rw [norm_mul,norm_pow]

    calc
      _ ≤ (KF/‖w‖^(p+1))*‖w‖^p :=
        mul_le_mul_of_nonneg_right hY (by positivity)

      _ = _ := by
        rw [pow_succ]
        field_simp [hwpos.ne'] <;> ring

  have hEq₁ :
      (kernelPolynomial c).eval w/E w =
        ((kernelPolynomial c).eval w/w^p)*
          (H w)⁻¹ := by

    dsimp only [H]
    rw [inv_div]
    field_simp [pow_ne_zero _ hw0,hE0] <;> ring

  have hEq₂ : Y*E w = (Y*w^p)*H w := by
    dsimp only [H]
    field_simp [pow_ne_zero _ hw0] <;> ring

  change
    ‖(kernelPolynomial c).eval w/E w‖
      ≤ (KP*A+KF*B)/‖w‖ ∧
    ‖Y*E w‖ ≤ (KP*A+KF*B)/‖w‖

  constructor

  · rw [hEq₁,norm_mul]

    calc
      _ ≤ (KP/‖w‖)*A :=
        mul_le_mul hP hHinv
          (norm_nonneg _) (by positivity)

      _ = KP*A/‖w‖ := by ring

      _ ≤ _ :=
        div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (by positivity))
          hwpos.le

  · rw [hEq₂,norm_mul]

    calc
      _ ≤ (KF/‖w‖)*B :=
        mul_le_mul hYpow hHnorm
          (norm_nonneg _) (by positivity)

      _ = KF*B/‖w‖ := by ring

      _ ≤ _ :=
        div_le_div_of_nonneg_right
          (le_add_of_nonneg_left (by positivity))
          hwpos.le

end
end Nuttall.DeficitII
