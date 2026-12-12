import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Metric Filter MeasureTheory
open scoped Topology Interval ENNReal NNReal

noncomputable section

/-- Integration of a common analytic germ along
a continuous family of linear contractions.

The integrated power series retains the original
radius of convergence. -/
theorem analyticAt_interval_linear_average
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : F → ℂ)
    (x0 : E) (y0 : F)
    (L : ℝ → E →L[ℂ] F)
    (ω : ℝ → ℂ)
    (hf : AnalyticAt ℂ f y0)
    (hL : ContinuousOn L (Icc (0 : ℝ) 1))
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hLn : ∀ s ∈ Icc (0 : ℝ) 1, ‖L s‖ ≤ 1)
    (hωn : ∀ s ∈ Icc (0 : ℝ) 1, ‖ω s‖ ≤ 1) :
    AnalyticAt ℂ
      (fun x =>
        ∫ s in (0 : ℝ)..1,
          ω s • f (y0 + L s (x - x0)))
      x0 := by

  obtain ⟨p, r, hp⟩ := hf

  let c (n : ℕ) (s : ℝ) :
      ContinuousMultilinearMap ℂ
        (fun _ : Fin n => E) ℂ :=
    ω s •
      (p n).compContinuousLinearMap
        (fun _ : Fin n => L s)

  let q : FormalMultilinearSeries ℂ E ℂ :=
    fun n => ∫ s in (0 : ℝ)..1, c n s

  have hsub :
      uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self

  have hc (n : ℕ) :
      ContinuousOn (c n) (Icc (0 : ℝ) 1) := by

    have hl :
        ContinuousOn
          (fun s : ℝ => fun _ : Fin n => L s)
          (Icc (0 : ℝ) 1) :=
      continuousOn_pi.mpr (fun _ => hL)

    have hh :=
      ((p n).compContinuousLinearMapLRight (E := fun _ : Fin n => E)).cont.comp_continuousOn hl

    exact hω.smul hh

  have hcn (n : ℕ) (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖c n s‖ ≤ ‖p n‖ := by

    have hcomp :
        ‖(p n).compContinuousLinearMap
          (fun _ : Fin n => L s)‖ ≤ ‖p n‖ := by

      calc
        _ ≤ ‖p n‖ *
            ∏ _i : Fin n, ‖L s‖ :=
          (p n).norm_compContinuousLinearMap_le _
        _ = ‖p n‖ * ‖L s‖ ^ n := by simp
        _ ≤ ‖p n‖ :=
          mul_le_of_le_one_right
            (norm_nonneg _)
            (pow_le_one₀
              (norm_nonneg _) (hLn s hs))

    dsimp only [c]
    rw [norm_smul]

    exact
      (mul_le_of_le_one_left
        (norm_nonneg _) (hωn s hs)).trans hcomp

  have hqn (n : ℕ) : ‖q n‖ ≤ ‖p n‖ := by

    have hh :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1)
        (f := c n) (C := ‖p n‖)
        (fun s hs => hcn n s (hsub hs))

    simpa [q] using hh

  have hrad : r ≤ q.radius :=
    hp.r_le.trans
      (FormalMultilinearSeries.radius_le_of_le hqn)

  refine ⟨q, r, ⟨hrad, hp.r_pos, ?_⟩⟩

  intro y hy

  have hyn : (‖y‖₊ : ℝ≥0∞) < r :=
    mem_eball_zero_iff.mp hy

  have hsum :
      Summable (fun n : ℕ => ‖p n‖ * ‖y‖ ^ n) :=
    p.summable_norm_mul_pow
      (r := ‖y‖₊) (hyn.trans_le hp.r_le)

  have hEval (n : ℕ) :
      q n (fun _ : Fin n => y) =
        ∫ s in (0 : ℝ)..1,
          c n s (fun _ : Fin n => y) := by

    let ev :=
      ContinuousMultilinearMap.apply ℂ
        (fun _ : Fin n => E) ℂ
        (fun _ : Fin n => y)

    have hi : IntervalIntegrable (c n) volume (0 : ℝ) 1 :=
      (hc n).intervalIntegrable_of_Icc
        (by norm_num : (0 : ℝ) ≤ 1)

    exact (ev.intervalIntegral_comp_comm hi).symm

  have hFn (n : ℕ) :
      ContinuousOn
        (fun s => c n s (fun _ : Fin n => y))
        (Icc (0 : ℝ) 1) :=
    (ContinuousMultilinearMap.apply ℂ
      (fun _ : Fin n => E) ℂ
      (fun _ : Fin n => y)).continuous.comp_continuousOn (hc n)

  have hbound (n : ℕ) (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖c n s (fun _ : Fin n => y)‖ ≤
        ‖p n‖ * ‖y‖ ^ n := by

    calc
      _ ≤ ‖c n s‖ *
          ∏ _i : Fin n, ‖y‖ :=
        (c n s).le_opNorm _
      _ = ‖c n s‖ * ‖y‖ ^ n := by simp
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (hcn n s hs) (by positivity)

  have hpoint (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      HasSum
        (fun n : ℕ =>
          c n s (fun _ : Fin n => y))
        (ω s • f (y0 + L s y)) := by

    have hl :
        ‖L s y‖ ≤ ‖y‖ := by
      exact ((L s).le_opNorm y).trans
        (mul_le_of_le_one_left
          (norm_nonneg _) (hLn s hs))

    have hln :
        ‖L s y‖₊ ≤ ‖y‖₊ := by
      exact_mod_cast hl

    have hmem :
        L s y ∈ Metric.eball (0 : F) r :=
      mem_eball_zero_iff.mpr
        ((ENNReal.coe_le_coe.mpr hln).trans_lt hyn)

    have hh :=
      (hp.hasSum hmem).const_smul (ω s)

    simpa only [c,
      ContinuousMultilinearMap.smul_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
      using hh

  have hIntegral :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := (0 : ℝ)) (b := 1) (μ := volume)
      (F := fun n s =>
        c n s (fun _ : Fin n => y))
      (f := fun s => ω s • f (y0 + L s y))
      (fun n _ => ‖p n‖ * ‖y‖ ^ n)
      (fun n =>
        ((hFn n).mono hsub).aestronglyMeasurable
          measurableSet_uIoc)
      (fun n => Eventually.of_forall
        (fun s hs => hbound n s (hsub hs)))
      (Eventually.of_forall (fun _ _ => hsum))
      (continuous_const.intervalIntegrable 0 1)
      (Eventually.of_forall
        (fun s hs => hpoint s (hsub hs)))

  simp_rw [hEval]

  simpa only [add_sub_cancel_left] using hIntegral

end

end Nuttall.DeficitII
