import Nuttall.DeficitIICentralPhaseDecay
import Nuttall.DeficitIISignedEndpointMultiplier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Interval

noncomputable section

/-- Uniform multiplier cap on a genuine
positive horizontal strip.

No sign assumption on the physical a. -/
theorem c26_positive_multiplier_cap
    {u h R e δ : ℝ} {w : ℂ}
    (hδ : 0 < δ)
    (hδu : δ ≤ u)
    (hh : 0 ≤ h)
    (hR : 1 ≤ R)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hw : δ ≤ w.re) :

    ‖phaseM u h R e w‖ ≤ 3/δ := by

  have hR0 : 0 < R := by linarith

  have hden (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      δ ≤ ‖phaseDenom u h w s‖ := by

    have hu' : δ ≤ u+h*s :=
      hδu.trans
        (le_add_of_nonneg_right
          (mul_nonneg hh hs.1))

    have H₁ :=
      mul_le_mul_of_nonneg_left hu'
        (sub_nonneg.mpr hs.2)

    have H₂ :=
      mul_le_mul_of_nonneg_left hw hs.1

    have hre :
        δ ≤ (phaseDenom u h w s).re := by

      simp only [
        phaseDenom, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero]

      linarith only [H₁,H₂]

    exact hre.trans (Complex.re_le_norm _)

  have hnorm : δ ≤ ‖w‖ :=
    hw.trans (Complex.re_le_norm w)

  have hInv : ‖w⁻¹‖ ≤ 1/δ := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hδ hnorm

  have hI :
      ‖∫ s in (0 : ℝ)..1,
        (phaseDenom u h w s)⁻¹‖ ≤ 1/δ := by

    have H :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1)
        (C := 1/δ)
        (f := fun s =>
          (phaseDenom u h w s)⁻¹)
        (fun s hs => by

          have hs' : s ∈ Icc (0 : ℝ) 1 := by
            rw [uIoc_of_le (by norm_num)] at hs
            exact Ioc_subset_Icc_self hs

          rw [norm_inv, ← one_div]

          exact one_div_le_one_div_of_le
            hδ (hden s hs'))

    simpa using H

  have hRate : 2/R ≤ 2 := by
    apply (div_le_iff₀ hR0).mpr
    linarith only [hR]

  unfold phaseM

  calc
    _ ≤
      ‖((2/R : ℝ) : ℂ)*w⁻¹‖ +
      ‖(e:ℂ)*
        (∫ s in (0 : ℝ)..1,
          (phaseDenom u h w s)⁻¹)‖ :=
      norm_add_le _ _

    _ = (2/R)*‖w⁻¹‖ +
          e*‖∫ s in (0 : ℝ)..1,
            (phaseDenom u h w s)⁻¹‖ := by

      rw [norm_mul, norm_mul,
        Complex.norm_of_nonneg
          (show 0 ≤ 2/R by positivity),
        Complex.norm_of_nonneg he]

    _ ≤ (2/R)*(1/δ)+e*(1/δ) :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          hInv (by positivity))
        (mul_le_mul_of_nonneg_left hI he)

    _ ≤ 2*(1/δ)+1*(1/δ) :=
      add_le_add
        (mul_le_mul_of_nonneg_right
          hRate (by positivity))
        (mul_le_mul_of_nonneg_right
          he1 (by positivity))

    _ = 3/δ := by ring

/-- C23 hCaps on the actual compact central band.

Use the signed physical saddle from A16,
the audited parameter box from A19a, and
the genuine correctionX with epsilon^6.

The bounds also hold at both horizontal
endpoints, which is stronger than hCaps. -/
theorem c26_physical_central_caps
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (xstar D J m η δ : ℝ)

    (he : 0 < e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)

    (hD : 0 ≤ D)
    (hJ : 0 ≤ J)
    (hm : 0 < m)
    (hη : 0 < η)

    (hδ : 0 < δ)
    (hδu : δ ≤ 1/2)
    (hδdepth : 2*δ ≤ m*η)
    (hsmall : e ≤ 192*m*η)

    (hmove : xstar-S.a ≤ D*e^3)
    (htip : χ S.b = S.a)

    (hLip : ∀ y ∈ Icc (-S.b) S.b,
      |χ y-χ S.b| ≤ J*|y-S.b|)

    (hdepth : ∀ y ∈ Icc (-S.b) S.b,
      m*(S.b-|y|) ≤ χ y-S.a) :

    let X := correctionX S.b xstar e χ
    let L := D+6*J+7

    ∀ y ∈ Icc (-S.b) S.b,
      η ≤ S.b-|y| →

      ∀ x ∈ Icc (χ y) (X y),

        δ ≤ x ∧

        ‖phaseM S.u S.h S.R e
          (cartPoint x y)‖ ≤ 3/δ ∧

        ‖cartPoint x y-
          cartPoint S.a S.b‖ ≤ L ∧

        ‖cartPoint x y-
          cartPoint S.a (-S.b)‖ ≤ L := by

  intro X L y hy hydepth x hx

  obtain ⟨_,_,_,_,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hR : 1 ≤ S.R := by
    linarith only [S.R_box.1]

  -- Actual positive separation of the
  -- central graph, even when S.a < 0.

  have hdep :
      m*η ≤ χ y-S.a :=
    (mul_le_mul_of_nonneg_left
      hydepth hm.le).trans (hdepth y hy)

  have hχlo : δ ≤ χ y := by
    linarith only [
      hdep,hδdepth,hbudget,hsmall,
      neg_abs_le S.a]

  have hχa : S.a ≤ χ y := by
    have H : 0 < m*η := mul_pos hm hη
    linarith only [hdep,H]

  have hxlo : δ ≤ x :=
    hχlo.trans hx.1

  have hxa : S.a ≤ x :=
    hχa.trans hx.1

  -- Uniform horizontal extent from the
  -- same physical endpoint and graph.

  have hLip' := hLip y hy

  rw [htip,
    abs_of_nonpos (sub_nonpos.mpr hy.2)]
    at hLip'

  have hY : -(y-S.b) ≤ 6 := by
    linarith only [hy.1,hb3]

  have hJY :=
    mul_le_mul_of_nonneg_left hY hJ

  have hχhi : χ y-S.a ≤ 6*J := by
    linarith only [
      le_abs_self (χ y-S.a),
      hLip',hJY]

  have he3 : e^3 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ he.le he1 3

  have he6 : e^6 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ he.le he1 6

  have hmove' : xstar-S.a ≤ D :=
    hmove.trans
      (mul_le_of_le_one_right hD he3)

  have hX :
      X y ≤ S.a+(D+6*J+1) := by

    change correctionX S.b xstar e χ y ≤ _

    unfold correctionX
    rw [correctionHeight_eq hy]

    apply max_le

    · linarith only [hmove',hJ]

    · linarith only [hχhi,he6,hD]

  have hxhi : x-S.a ≤ D+6*J+1 := by
    linarith only [hx.2,hX]

  refine ⟨hxlo,?_,?_,?_⟩

  -- Literal B5 multiplier bound.
  · exact c26_positive_multiplier_cap
      hδ (hδu.trans S.u_lower)
      S.h_pos.le hR he.le he1
      (by simpa using hxlo)

  -- Upper endpoint distance.
  · have H :=
      c23_cart_distance S.a x y S.b

    rw [abs_of_nonneg (sub_nonneg.mpr hxa),
      abs_of_nonpos (sub_nonpos.mpr hy.2)]
      at H

    change _ ≤ D+6*J+7

    linarith only [H,hxhi,hy.1,hb3]

  -- Lower endpoint distance.
  · have H :=
      c23_cart_distance S.a x y (-S.b)

    rw [abs_of_nonneg (sub_nonneg.mpr hxa),
      abs_of_nonneg (sub_nonneg.mpr hy.1)]
      at H

    change _ ≤ D+6*J+7

    linarith only [H,hxhi,hy.2,hb3]

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c26_positive_multiplier_cap
#print axioms Nuttall.DeficitII.c26_physical_central_caps
