import Nuttall.DeficitIIFirstModeMonicCauchyNormalization
import Nuttall.DeficitIIFirstModeWeightedCauchyFarField
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Polynomial Matrix
open Set Filter MeasureTheory Bornology
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot

open scoped Polynomial Matrix BigOperators Topology

noncomputable section

set_option maxHeartbeats 1500000

/-- A polynomial of degree strictly below p,
    in the existing CD coefficient notation. -/
private theorem c84_cdPoly_div_pow_zero
    {m p : ℕ} (hm : m ≤ p)
    (c : Fin m → ℂ) :

    Tendsto
      (fun w : ℂ => (cdPoly c).eval w/w^p)
      (cocompact ℂ) (𝓝 0) := by

  classical

  have hi :
      Tendsto (fun w : ℂ => w⁻¹)
        (cocompact ℂ) (𝓝 0) := by

    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded

  have hTerm (i : Fin m) :

      Tendsto
        (fun w : ℂ =>
          c i*(w⁻¹)^(p-i.val))
        (cocompact ℂ) (𝓝 0) := by

    have hn : p-i.val ≠ 0 := by
      have := i.isLt
      omega

    simpa only [zero_pow hn,mul_zero] using
      (tendsto_const_nhds (x := c i)).mul
        (hi.pow (p-i.val))

  have hSum (s : Finset (Fin m)) :

      Tendsto
        (fun w : ℂ =>
          ∑ i ∈ s, c i*(w⁻¹)^(p-i.val))
        (cocompact ℂ) (𝓝 0) := by

    induction s using Finset.induction_on with

    | empty =>
        simpa only [Finset.sum_empty] using
          (tendsto_const_nhds (x := (0:ℂ)))

    | @insert i s hs ih =>
        simpa only [Finset.sum_insert hs,
          add_zero] using
          (hTerm i).add ih

  refine (hSum Finset.univ).congr' ?_

  filter_upwards [
    (isCompact_singleton
      (x := (0:ℂ))).compl_mem_cocompact
    ] with w hw

  have hw₀ : w ≠ 0 := by
    simpa using hw

  rw [cd_poly_eval,Finset.sum_div]

  apply Finset.sum_congr rfl
  intro i _

  have hle : i.val ≤ p :=
    i.isLt.le.trans hm

  rw [inv_pow,← div_eq_mul_inv]

  apply
    (div_eq_div_iff
      (pow_ne_zero _ hw₀)
      (pow_ne_zero _ hw₀)).2

  rw [mul_assoc,← pow_add,
    Nat.add_sub_of_le hle]

/-- Both literal polynomial ratios use p=n+1.

    The lower polynomial retains the actual
    factor -1/h_n, not a renormalized copy. -/
private theorem c84_cd_polynomial_limits
    (ℓ : CDFunctional) (n : ℕ) :

    Tendsto
      (fun w : ℂ =>
        (c81CDPolynomial ℓ n 0).eval w/
          w^(n+1))
      (cocompact ℂ) (𝓝 1)

    ∧

    Tendsto
      (fun w : ℂ =>
        (c81CDPolynomial ℓ n 1).eval w/
          w^(n+1))
      (cocompact ℂ) (𝓝 0) := by

  have hNZ :
      ∀ᶠ w : ℂ in cocompact ℂ, w ≠ 0 := by

    filter_upwards [
      (isCompact_singleton
        (x := (0:ℂ))).compl_mem_cocompact
      ] with w hw

    simpa using hw

  have hi :
      Tendsto (fun w : ℂ => w⁻¹)
        (cocompact ℂ) (𝓝 0) := by

    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded

  have hUp :
      Tendsto
        (fun w : ℂ =>
          (cdMonic ℓ (n+1)).eval w/w^(n+1))
        (cocompact ℂ) (𝓝 1) := by

    have H :=
      (tendsto_const_nhds (x := (1:ℂ))).sub
        (c84_cdPoly_div_pow_zero
          (le_refl (n+1))
          (cdLower ℓ (n+1)))

    have H' :
        Tendsto
          (fun w : ℂ =>
            1-(cdPoly
              (cdLower ℓ (n+1))).eval w/
                w^(n+1))
          (cocompact ℂ) (𝓝 1) := by

      simpa only [sub_zero] using H

    refine H'.congr' ?_

    filter_upwards [hNZ] with w hw

    rw [cdMonic,Polynomial.eval_sub,
      Polynomial.eval_X_pow,sub_div,
      div_self (pow_ne_zero _ hw)]

  have hDown :
      Tendsto
        (fun w : ℂ =>
          (cdMonic ℓ n).eval w/w^(n+1))
        (cocompact ℂ) (𝓝 0) := by

    have H :=
      hi.sub
        (c84_cdPoly_div_pow_zero
          (Nat.le_succ n) (cdLower ℓ n))

    have H' :
        Tendsto
          (fun w : ℂ =>
            w⁻¹-(cdPoly
              (cdLower ℓ n)).eval w/
                w^(n+1))
          (cocompact ℂ) (𝓝 0) := by

      simpa only [sub_zero] using H

    refine H'.congr' ?_

    filter_upwards [hNZ] with w hw

    have hStep :
        w^n/w^(n+1) = w⁻¹ := by

      rw [pow_succ]

      field_simp [hw,pow_ne_zero n hw] <;>
        ring

    rw [cdMonic,Polynomial.eval_sub,
      Polynomial.eval_X_pow,sub_div,hStep]

  refine ⟨?_,?_⟩

  · simpa only [c81CDPolynomial,
      if_pos rfl, if_true] using hUp

  · have H :=
      (tendsto_const_nhds
        (x := -(cdNorm ℓ n)⁻¹)).mul hDown

    simpa only [c81CDPolynomial,
      if_neg (by decide : (1:Fin 2) ≠ 0),
      Polynomial.eval_mul,Polynomial.eval_C,
      mul_div_assoc,mul_zero] using H

/-- The actual matrix, assembled directly
    from the existing normalized C81 rows. -/
def c84CDMatrix
    (q n : ℕ) {e : ℝ}
    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ)
    (ℓ : CDFunctional)
    (w : ℂ) :

    Matrix (Fin 2) (Fin 2) ℂ :=

  fun i j =>
    (c81NormalizedCDRow q n S χ ℓ i w).ofLp j

/-- C84: full normalization of the literal
    inhomogeneous first-mode CD matrix.

    The two base determinants are explicit
    LOCAL INPUTS, used only through C82/C81.

    No reverse implication to nonsingularity
    is asserted or used. -/
theorem c84_actual_cd_matrix_tendsto_one
    (q n : ℕ)
    {e L Kmax : ℝ}

    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))

    (χ : ℝ → ℝ)
    (x₀ : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (hd : 144 ≤ 4*(q:ℝ)*e)
    (heM : e*(|S.a|+1) ≤ 2)
    (hL : 0 ≤ L)

    (hχ : ContinuousOn χ (Icc (-S.b) S.b))

    (hends : χ (-S.b)=S.a ∧ χ S.b=S.a)

    (hGraph : ∀ y ∈ Ioo (-S.b) S.b,
      S.a < χ y)

    (hSlope : ∀ y ∈ Ioo (-S.b) S.b,
      |deriv χ y| ≤ L)

    (hCutSlit :
      curvedCut S.b χ ⊆ Complex.slitPlane)

    (hKmax : ∀ w ∈ curvedCut S.b χ,
      ‖w‖ ≤ Kmax)

    (hI : ∀ j : ℕ,
      Integrable
        (firstModeMonomialDensity
          q j S.a S.b
          (4*(q:ℝ)*e) e χ))

    (hTransport : ∀ j : ℕ,

      (∫ y, firstModeMonomialDensity
        q j S.a S.b
        (4*(q:ℝ)*e) e χ y) =

        (2*(Real.pi:ℂ)*I) *
          normalizedStraightMoment
            (firstModeWeight
              q (4*(q:ℝ)*e) e)
            x₀ j)

    (h0 : (firstModeMomentMatrix
      q n (4*(q:ℝ)*e) e x₀).det ≠ 0)

    (h1 : (firstModeMomentMatrix
      q (n+1) (4*(q:ℝ)*e) e x₀).det ≠ 0) :

    let d := 4*(q:ℝ)*e

    let ℓ := tempoD10Functional
      q d e S.a S.b χ hI

    let F :=
      cocompact ℂ ⊓
        𝓟 ((range
          (physicalMomentPoint S.a S.b χ))ᶜ)

    Tendsto
      (c84CDMatrix q n S χ ℓ)
      F (𝓝 1) := by

  classical

  intro d ℓ F

  let γ := physicalMomentPoint S.a S.b χ

  let lam := ((n+1:ℕ):ℝ)/(q:ℝ)

  let ell := calibratedMellinLevel
    S.a S.u S.h S.R lam e

  let A := Complex.exp (-(q:ℂ)*(ell/2))
  let B := Complex.exp ((q:ℂ)*ell/2)

  let E (w : ℂ) :=
    physicalMellinOuterExponential
      S.a S.b S.u S.h S.R
      lam e (q:ℝ) χ ell w

  let T (w : ℂ) := E w/w^(n+1)

  let P (i : Fin 2) (w : ℂ) :=
    (c81CDPolynomial ℓ n i).eval w/
      w^(n+1)

  let g (i : Fin 2) :=
    firstModeSourceDensity
      q (n+2) S.a S.b d e χ
      (c81CDCoeff ℓ n i)

  let Rem (i : Fin 2) (w : ℂ) :=
    cauchyArcCauchyScale 1 *
      cauchySourceTransform volume γ
        (fun t => (γ t)^(n+1)*g i t) w

  have hF : F ≤ cocompact ℂ := inf_le_left

  have hOff : ∀ᶠ w in F, w ∉ range γ :=
    (Filter.eventually_mem_principal
      ((range γ)ᶜ)).filter_mono
        (show F ≤ 𝓟 ((range γ)ᶜ) from
          inf_le_right)

  have hNorm :
      Tendsto (fun w : ℂ => ‖w‖)
        F atTop :=

    tendsto_norm_cocompact_atTop.mono_left hF

  have hNZ : ∀ᶠ w : ℂ in F, w ≠ 0 := by

    filter_upwards [
      hNorm.eventually_ge_atTop (1:ℝ)
      ] with w hw

    exact norm_ne_zero_iff.mp
      (ne_of_gt (zero_lt_one.trans_le hw))

  -- Exact calibrated exponential constants.
  have hA : A ≠ 0 := Complex.exp_ne_zero _

  have hAB : B*A = 1 := by

    unfold A B

    rw [← Complex.exp_add,
      show (q:ℂ)*ell/2+
        -(q:ℂ)*(ell/2) = 0 by ring,
      Complex.exp_zero]

  have hAeq :
      Complex.exp (-((q:ℂ)*ell/2)) = A := by

    unfold A
    congr 1
    ring

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hRank :
      (q:ℝ)*lam = ((n+1:ℕ):ℝ) := by

    unfold lam
    field_simp [hqR.ne']

  have hT :
      Tendsto T F (𝓝 A) :=

    (physicalMellinOuterExponential_ratio_tendsto
      S.b_pos hu S.h_pos S.b_eq hRank
      hχ hGraph ell).mono_left hF

  obtain ⟨hP₀raw,hP₁raw⟩ :=
    c84_cd_polynomial_limits ℓ n

  have hP₀ : Tendsto (P 0) F (𝓝 1) :=
    hP₀raw.mono_left hF

  have hP₁ : Tendsto (P 1) F (𝓝 0) :=
    hP₁raw.mono_left hF

  -- C83 is used independently for each row.
  -- No vanishing moment enters this step.
  have hRem (i : Fin 2) :
      Tendsto (Rem i) F (𝓝 0) := by

    obtain ⟨_,R,K,hR,hK,hBound⟩ :=

      c83_weighted_source_farField
        hq hd he S.b_pos heM hL
        hχ hends hSlope hCutSlit hKmax
        (c81CDCoeff ℓ n i) (n+1)

    apply Metric.tendsto_nhds.2

    intro r hr

    filter_upwards [
      hOff,
      hNorm.eventually_ge_atTop
        (max R ((K+1)/r))
      ] with w hoff hw

    have hwR : R ≤ ‖w‖ :=
      (le_max_left _ _).trans hw

    have hwpos : 0 < ‖w‖ :=
      hR.trans_le hwR

    have hLarge : K+1 ≤ ‖w‖*r :=

      (div_le_iff₀ hr).mp
        ((le_max_right _ _).trans hw)

    rw [dist_zero_right]

    calc
      ‖Rem i w‖ ≤ K/‖w‖ :=
        (hBound w hwR hoff).2

      _ < r :=
        (div_lt_iff₀ hwpos).2
          (by linarith only [hLarge])

  -- Exact formulas for the first column.
  have hFirst (i : Fin 2) (w : ℂ)
      (hw : w ≠ 0) :

      c84CDMatrix q n S χ ℓ w i 0 =

        cdTempoLeftGauge
          ((q:ℂ)*ell/2) i i *
          (P i w/T w) := by

    change
      cdTempoLeftGauge
        ((q:ℂ)*ell/2) i i *
          ((Nuttall.DeficitI.HomogeneousRow.kernelPolynomial
            (c81CDCoeff ℓ n i)).eval w/E w)
      = _

    rw [c81_kernelPolynomial_eq]

    have hEw : E w ≠ 0 :=
      Complex.exp_ne_zero _

    unfold P T

    field_simp [hEw,
      pow_ne_zero (n+1) hw] <;> ring

  have hGauge₀ :
      cdTempoLeftGauge
        ((q:ℂ)*ell/2) 0 0 = A := by

    simpa [cdTempoLeftGauge] using hAeq

  have hGauge₁ :
      cdTempoLeftGauge
        ((q:ℂ)*ell/2) 1 1 = B := by

    simp [cdTempoLeftGauge,B]

  -- The only use of the two assumed
  -- nonzero base determinants.
  have hSecond :=

    c82_actual_cd_second_column
      q n S χ x₀ hχ hends
      hI hTransport h0 h1

  -- Entry (0,0): monic leading coefficient.
  have h00 :
      Tendsto
        (fun w =>
          c84CDMatrix q n S χ ℓ w 0 0)
        F (𝓝 1) := by

    have H :=
      (tendsto_const_nhds (x := A)).mul
        (hP₀.div hT hA)

    have H' :
        Tendsto
          (fun w => A*(P 0 w/T w))
          F (𝓝 1) := by

      simpa only [Pi.div_apply, one_div,
        mul_inv_cancel₀ hA] using H

    refine H'.congr' ?_

    filter_upwards [hNZ] with w hw

    rw [hFirst 0 w hw,hGauge₀]

  -- Entry (1,0): one lower polynomial degree.
  have h10 :
      Tendsto
        (fun w =>
          c84CDMatrix q n S χ ℓ w 1 0)
        F (𝓝 0) := by

    have H :=
      (tendsto_const_nhds (x := B)).mul
        (hP₁.div hT hA)

    have H' :
        Tendsto
          (fun w => B*(P 1 w/T w))
          F (𝓝 0) := by

      simpa only [Pi.div_apply,zero_div,mul_zero] using H

    refine H'.congr' ?_

    filter_upwards [hNZ] with w hw

    rw [hFirst 1 w hw,hGauge₁]

  -- Entry (0,1): actual upper Cauchy remainder.
  have h01 :
      Tendsto
        (fun w =>
          c84CDMatrix q n S χ ℓ w 0 1)
        F (𝓝 0) := by

    have H :=
      ((tendsto_const_nhds (x := A)).mul
        hT).mul (hRem 0)

    have H' :
        Tendsto
          (fun w => A*T w*Rem 0 w)
          F (𝓝 0) := by

      simpa only [mul_zero] using H

    refine H'.congr' ?_

    filter_upwards [hNZ,hOff] with w hw hoff

    have H₀ := (hSecond w hw hoff).2.2.1

    change
      c84CDMatrix q n S χ ℓ w 0 1 =
        Complex.exp (-((q:ℂ)*ell/2)) *
          T w*Rem 0 w at H₀

    rw [hAeq] at H₀

    exact H₀.symm

  -- Entry (1,1): exact inhomogeneous unit.
  have h11 :
      Tendsto
        (fun w =>
          c84CDMatrix q n S χ ℓ w 1 1)
        F (𝓝 1) := by

    have H :=
      ((tendsto_const_nhds (x := B)).mul
        hT).mul
          ((tendsto_const_nhds
            (x := (1:ℂ))).add (hRem 1))

    have H' :
        Tendsto
          (fun w => B*T w*(1+Rem 1 w))
          F (𝓝 1) := by

      simpa only [add_zero,hAB,mul_one] using H

    refine H'.congr' ?_

    filter_upwards [hNZ,hOff] with w hw hoff

    have H₁ := (hSecond w hw hoff).2.2.2

    change
      c84CDMatrix q n S χ ℓ w 1 1 =
        B*T w*(1+Rem 1 w) at H₁

    exact H₁.symm

  -- Exact matrix convergence from all
  -- four coordinates, not only the diagonal.
  apply tendsto_pi_nhds.mpr

  intro i

  apply tendsto_pi_nhds.mpr

  intro j

  fin_cases i <;> fin_cases j

  · simpa [Matrix.one_apply] using h00
  · simpa [Matrix.one_apply] using h01
  · simpa [Matrix.one_apply] using h10
  · simpa [Matrix.one_apply] using h11

end
end Nuttall.DeficitII


