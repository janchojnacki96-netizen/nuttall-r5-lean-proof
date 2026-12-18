import Nuttall.DeficitIIBetaCancellation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.GroupWithZero

namespace Nuttall.DeficitII

open Filter
open scoped Topology ComplexConjugate

noncomputable section

/-- Derive the scaled sinh asymptotic from the
actual exponential asymptotic in Tempo §8. -/
theorem c10_sinh_scale
    {ι : Type*}
    (l : Filter ι)
    (ε : ι → ℝ)
    (g : ι → ℂ)
    (B : ℝ)
    (hB : 0 < B)
    (hε : Tendsto ε l (𝓝 0))
    (hεpos : ∀ᶠ i in l, 0 < ε i)
    (hExp :
      Tendsto
        (fun i => ‖Complex.exp (g i)‖ ^ 2 / ε i)
        l (𝓝 (B / 2))) :
    Tendsto
      (fun i =>
        ε i * ‖Real.sinh (2 * (g i).re)‖)
      l (𝓝 B⁻¹) := by

  let u : ι → ℝ :=
    fun i => Real.exp (2 * (g i).re)

  have hu :
      Tendsto (fun i => u i / ε i)
        l (𝓝 (B / 2)) := by
    simpa only [u, Complex.norm_exp,
      pow_two, two_mul, Real.exp_add]
      using hExp

  have hA' :
      Tendsto
        (fun i => (u i / ε i) * ε i ^ 2)
        l (𝓝 0) := by
    simpa using hu.mul (hε.pow 2)

  have hA :
      Tendsto (fun i => ε i * u i)
        l (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ hA'
    filter_upwards [hεpos] with i hi
    field_simp [hi.ne'] <;> ring

  have hhalf : B / 2 ≠ 0 :=
    ne_of_gt (div_pos hB (by norm_num))

  have hInv :
      Tendsto
        (fun i => (u i / ε i)⁻¹)
        l (𝓝 (B / 2)⁻¹) :=
    hu.inv₀ hhalf

  have hraw :
      Tendsto
        (fun i =>
          ((u i / ε i)⁻¹ - ε i * u i) / 2)
        l (𝓝 (((B / 2)⁻¹ - 0) / 2)) :=
    (hInv.sub hA).div
      tendsto_const_nhds (by norm_num)

  have hlim :
      ((B / 2)⁻¹ - 0) / 2 = B⁻¹ := by
    field_simp [hB.ne'] <;> ring

  rw [hlim] at hraw

  have H := hraw.norm

  have hnorm :
      ‖B⁻¹‖ = B⁻¹ := by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hB.le)]

  rw [hnorm] at H

  refine Filter.Tendsto.congr' ?_ H

  filter_upwards [hεpos] with i hi

  have hne : u i ≠ 0 :=
    (Real.exp_pos _).ne'

  have he :
      ((u i / ε i)⁻¹ - ε i * u i) / 2 =
        -(ε i * Real.sinh (2 * (g i).re)) := by
    rw [Real.sinh_eq, Real.exp_neg]
    change
      ((u i / ε i)⁻¹ - ε i * u i) / 2 =
        -(ε i * ((u i - (u i)⁻¹) / 2))
    field_simp [hi.ne', hne] <;> ring

  rw [he, norm_neg, norm_mul,
    Real.norm_eq_abs, abs_of_pos hi]

/-- Transport the complex derivative asymptotic
i ε² g' → 1/(4B²) to its real norm. -/
theorem c10_derivative_norm_limit
    {ι : Type*}
    (l : Filter ι)
    (ε : ι → ℝ)
    (gp : ι → ℂ)
    (B : ℝ)
    (hB : 0 < B)
    (h :
      Tendsto
        (fun i =>
          ((ε i ^ 2 : ℝ) : ℂ) *
            (Complex.I * gp i))
        l (𝓝
          ((1 / (4 * B ^ 2) : ℝ) : ℂ))) :
    Tendsto
      (fun i => ε i ^ 2 * ‖gp i‖)
      l (𝓝 (1 / (4 * B ^ 2))) := by
  have H := h.norm
  have hconst :
      ‖((1 / (4 * B ^ 2) : ℝ) : ℂ)‖ =
        1 / (4 * B ^ 2) :=
    Complex.norm_of_nonneg (by positivity)
  rw [hconst] at H
  refine Filter.Tendsto.congr ?_ H
  intro i
  rw [norm_mul,
    Complex.norm_of_nonneg (sq_nonneg (ε i)),
    norm_mul, Complex.norm_I, one_mul]

/-- Full beta/epsilon limit for the actual model
kernel, with D₀ cancellation proved rather than assumed.

The hypotheses are the primitive asymptotic and
reflection statements from Tempo §8. -/
theorem c10_beta_div_epsilon_limit
    {ι : Type*}
    (l : Filter ι)
    (ε : ι → ℝ)
    (z v g h gp D E : ι → ℂ)
    (n : ι → ℤ)
    (B : ℝ)
    (hB : 0 < B)
    (hε : Tendsto ε l (𝓝 0))
    (hεpos : ∀ᶠ i in l, 0 < ε i)
    (hExp :
      Tendsto
        (fun i => ‖Complex.exp (g i)‖ ^ 2 / ε i)
        l (𝓝 (B / 2)))
    (hDerivative :
      Tendsto
        (fun i =>
          ((ε i ^ 2 : ℝ) : ℂ) *
            (Complex.I * gp i))
        l (𝓝
          ((1 / (4 * B ^ 2) : ℝ) : ℂ)))
    (hGap :
      Tendsto
        (fun i => ‖v i - z i‖)
        l (𝓝 4))
    (hReflection :
      ∀ᶠ i in l,
        h i = -conj (g i) +
          n i •
            (2 * (Real.pi : ℂ) * Complex.I))
    (hDReflection :
      ∀ᶠ i in l, E i = conj (D i))
    (hNZ :
      ∀ᶠ i in l,
        v i - z i ≠ 0 ∧
        gp i ≠ 0 ∧ D i ≠ 0) :
    Tendsto
      (fun i =>
        c10Beta
          (c10Diagonal (gp i) (D i))
          (c10Off (z i) (v i)
            (g i) (h i) (D i) (E i)) /
          ε i)
      l (𝓝 B) := by

  -- The numerator asymptotic follows from exp(g).

  have hSinh :=
    c10_sinh_scale l ε g B
      hB hε hεpos hExp

  have hNum :
      Tendsto
        (fun i =>
          ε i *
            ‖Complex.sinh (h i - g i)‖)
        l (𝓝 B⁻¹) := by
    refine Filter.Tendsto.congr' ?_ hSinh
    filter_upwards [hReflection] with i hi
    rw [c10_sinh_branch
      (g i) (h i) (n i) hi,
      Complex.norm_real,
      show -2 * (g i).re =
        -(2 * (g i).re) by ring,
      Real.sinh_neg, norm_neg]

  -- The derivative limit supplies the denominator.

  have hDeriv :=
    c10_derivative_norm_limit
      l ε gp B hB hDerivative

  have hDen :
      Tendsto
        (fun i =>
          ‖v i - z i‖ *
            (ε i ^ 2 * ‖gp i‖))
        l (𝓝 (4 * (1 / (4 * B ^ 2)))) :=
    hGap.mul hDeriv

  have hDenNZ :
      4 * (1 / (4 * B ^ 2)) ≠ 0 := by
    positivity

  have H := hNum.div hDen hDenNZ

  have hlim :
      B⁻¹ / (4 * (1 / (4 * B ^ 2))) =
        B := by
    field_simp [hB.ne'] <;> ring

  rw [hlim] at H

  -- Recover the exact kernel beta, cancel D₀,
  -- and identify the remaining scaled quotient.

  refine Filter.Tendsto.congr' ?_ H

  filter_upwards [hεpos, hDReflection, hNZ]
    with i hi hd hn

  rw [c10_beta_cancel_D
    (z i) (v i) (g i) (h i)
    (gp i) (D i) (E i)
    hn.1 hn.2.1 hn.2.2 hd]

  change
    (ε i * ‖Complex.sinh (h i - g i)‖) /
      (‖v i - z i‖ *
        (ε i ^ 2 * ‖gp i‖)) =
    (‖Complex.sinh (h i - g i)‖ /
      (‖v i - z i‖ * ‖gp i‖)) / ε i

  have hgapNZ :
      ‖v i - z i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hn.1

  have hgpNZ :
      ‖gp i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hn.2.1

  field_simp [hi.ne', hgapNZ, hgpNZ] <;> ring

/-- The constant used in Tempo. -/
theorem c10_B_pos :
    0 < 2 * Real.log 2 := by
  exact mul_pos
    (by norm_num)
    (Real.log_pos (by norm_num))

end

end Nuttall.DeficitII
