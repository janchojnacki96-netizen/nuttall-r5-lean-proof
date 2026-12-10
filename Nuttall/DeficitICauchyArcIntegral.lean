module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set

/-- Squared normal-decay envelope, including h=0. -/
def cauchyArcNormalMajorant (h u : ℝ) : ℝ :=
  h ^ 2 / (u ^ 2 + h ^ 2)

theorem cauchyArcNormalMajorant_nonneg
    (h u : ℝ) :
    0 ≤ cauchyArcNormalMajorant h u := by
  unfold cauchyArcNormalMajorant
  positivity

private theorem arcInverseSquare_tail
    {H : ℝ} (hH : 0 < H) :
    IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹) (Ioi H) ∧
      (∫ u in Ioi H, (u ^ 2)⁻¹) = H⁻¹ := by

  have he (u : ℝ) (hu : u ∈ Ioi H) :
      u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
    rw [Real.rpow_neg
      (hH.trans (mem_Ioi.mp hu)).le,
      Real.rpow_two]

  constructor
  · exact
      (integrableOn_Ioi_rpow_of_lt
        (a := (-2 : ℝ)) (by norm_num) hH).congr_fun he measurableSet_Ioi
  · calc
      _ = ∫ u in Ioi H, u ^ (-2 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro u hu
        exact (he u hu).symm
      _ = H⁻¹ := by
        have hi :=
          integral_Ioi_rpow_of_lt
            (a := (-2 : ℝ)) (by norm_num) hH
        rw [hi]
        norm_num [Real.rpow_neg_one]

/-- The central interval and two inverse-square tails
give the integral bound 4H. -/
private theorem arcNormalMajorant_positive
    {H : ℝ} (hH : 0 < H) :
    Integrable (cauchyArcNormalMajorant H) volume ∧
      (∫ u : ℝ, cauchyArcNormalMajorant H u) ≤
        4 * H := by

  let c : ℝ → ℝ :=
    (Icc (-H) H).indicator (fun _ => 1)

  let p : ℝ → ℝ :=
    (Ioi H).indicator
      (fun u => H ^ 2 * (u ^ 2)⁻¹)

  let n : ℝ → ℝ :=
    fun u => p (-u)

  obtain ⟨htail, htailInt⟩ :=
    arcInverseSquare_tail hH

  have hc : Integrable c volume := by
    apply (integrable_indicator_iff
      measurableSet_Icc).2
    exact integrableOn_const (by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top)

  have hp : Integrable p volume := by
    apply (integrable_indicator_iff
      measurableSet_Ioi).2
    exact htail.const_mul (H ^ 2)

  have hn : Integrable n volume := by
    simpa only [n, neg_one_mul] using
      (integrable_comp_mul_left_iff p
        (R := (-1 : ℝ)) (by norm_num)).2 hp

  have hIc : (∫ u : ℝ, c u) = 2 * H := by
    dsimp [c]
    rw [integral_indicator measurableSet_Icc,
      setIntegral_const,
      Real.volume_real_Icc_of_le
        (by linarith only [hH] : -H ≤ H),
      smul_eq_mul, mul_one]
    ring

  have hIp : (∫ u : ℝ, p u) = H := by
    dsimp [p]
    rw [integral_indicator measurableSet_Ioi,
      integral_const_mul, htailInt]
    field_simp [hH.ne'] <;> ring

  have hIn : (∫ u : ℝ, n u) = H := by
    calc
      _ = ∫ u : ℝ, p ((-1 : ℝ) * u) := by
        simp only [n, neg_one_mul]
      _ = _ := by
        rw [Measure.integral_comp_mul_left, hIp]
        norm_num

  have hcn (u : ℝ) : 0 ≤ c u := by
    by_cases hu : u ∈ Icc (-H) H <;>
      simp [c, hu]

  have hpn (u : ℝ) : 0 ≤ p u := by
    by_cases hu : u ∈ Ioi H
    · simp only [p, Set.indicator_of_mem hu]
      positivity
    · simp [p, hu]

  have hnn (u : ℝ) : 0 ≤ n u :=
    hpn (-u)

  have htailbound (u : ℝ) (hu : u ≠ 0) :
      cauchyArcNormalMajorant H u ≤
        H ^ 2 * (u ^ 2)⁻¹ := by
    unfold cauchyArcNormalMajorant
    have hd : 0 < u ^ 2 := by positivity
    simpa only [div_eq_mul_inv] using
      div_le_div_of_nonneg_left
        (sq_nonneg H) hd
        (le_add_of_nonneg_right (sq_nonneg H))

  have hdom (u : ℝ) :
      cauchyArcNormalMajorant H u ≤
        c u + p u + n u := by

    by_cases hu : |u| ≤ H
    · -- Central interval.
      have hum : u ∈ Icc (-H) H :=
        abs_le.mp hu

      have hcu : c u = 1 := by
        simp [c, hum]

      have hw : cauchyArcNormalMajorant H u ≤ 1 := by
        unfold cauchyArcNormalMajorant
        apply (div_le_iff₀
          (by positivity : 0 < u ^ 2 + H ^ 2)).2
        nlinarith [sq_nonneg u]

      rw [hcu]
      linarith only [hw, hpn u, hnn u]

    · -- The two tails.
      have hout : H < |u| :=
        lt_of_not_ge hu

      rcases le_or_gt 0 u with hu0 | hu0

      · rw [abs_of_nonneg hu0] at hout

        have hpu :
            p u = H ^ 2 * (u ^ 2)⁻¹ := by
          simp [p, show u ∈ Ioi H from hout]

        have hne : u ≠ 0 :=
          (hH.trans hout).ne'

        have hw := htailbound u hne

        rw [hpu]
        linarith only [hw, hcn u, hnn u]

      · rw [abs_of_neg hu0] at hout

        have hnu :
            n u = H ^ 2 * (u ^ 2)⁻¹ := by
          simp [n, p,
            show -u ∈ Ioi H from hout, neg_sq]

        have hw := htailbound u hu0.ne

        rw [hnu]
        linarith only [hw, hcn u, hpn u]

  have hsum : Integrable
      (fun u => c u + p u + n u) volume :=
    (hc.add hp).add hn

  have hw : Integrable
      (cauchyArcNormalMajorant H) volume := by

    refine hsum.mono' ?_ ?_

    · have hm : Measurable
          (cauchyArcNormalMajorant H) := by
        unfold cauchyArcNormalMajorant
        fun_prop
      exact hm.aestronglyMeasurable

    · refine ae_of_all _ (fun u => ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg
          (cauchyArcNormalMajorant_nonneg H u)]
      exact hdom u

  refine ⟨hw, ?_⟩

  calc
    _ ≤ ∫ u : ℝ, c u + p u + n u :=
      integral_mono hw hsum hdom
    _ = _ := by
      change (∫ u : ℝ, (c + p) u + n u) = _
      rw [integral_add (hc.add hp) hn]
      change (∫ u : ℝ, c u + p u) + (∫ u : ℝ, n u) = _
      rw [integral_add hc hp, hIc, hIp, hIn]
      ring

/-- Signed normal distance, with no restriction h ≠ 0. -/
theorem cauchyArcNormalMajorant_integral_bound
    (h : ℝ) :
    Integrable (cauchyArcNormalMajorant h) volume ∧
      (∫ u : ℝ, cauchyArcNormalMajorant h u) ≤
        4 * |h| := by

  by_cases hh : h = 0

  · subst h
    have he : cauchyArcNormalMajorant 0 = (0 : ℝ → ℝ) := by
      funext u
      simp [cauchyArcNormalMajorant]
    rw [he]
    simp

  · have he :
        cauchyArcNormalMajorant |h| =
          cauchyArcNormalMajorant h := by
      funext u
      simp only [cauchyArcNormalMajorant, sq_abs]

    have hb :=
      arcNormalMajorant_positive (abs_pos.mpr hh)

    rwa [he] at hb

end Nuttall.DeficitI

