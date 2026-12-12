import Nuttall.DeficitIISaddleLocalBranch

namespace Nuttall.DeficitII

open Set Metric Complex
open Nuttall.DeficitI
open scoped NNReal

noncomputable section

/-- Assemble the already proved quantitative
inverse chart for the regular saddle coordinate. -/
def tempoSaddleInverseData
    (H : ℂ → ℂ) (r : ℝ)
    (hr : 0 < r)
    (h0 : (1 / 2 : ℝ) ≤ ‖H 0‖)
    (ha : ∀ z ∈ closedBall (0 : ℂ) r,
      AnalyticAt ℂ H (z ^ 2))
    (hnear : ∀ z ∈ closedBall (0 : ℂ) r,
      ‖tempoSaddleMapDeriv H z - H 0‖ ≤
        (1 / 8 : ℝ) * ‖H 0‖) :
    QuantitativeInverseChartData where

  F := tempoSaddleMap H
  F₁ := tempoSaddleMapDeriv H
  center := 0
  A := H 0
  R := r
  η := ⟨1 / 8, by norm_num⟩
  R_pos := hr
  η_small := by
    change (1 / 8 : ℝ) ≤ 1 / 8
    exact le_rfl
  A_ne := norm_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le h0)
  zero := tempoSaddleMap_zero H
  atCenter := tempoSaddleMapDeriv_zero H
  analytic := fun z hz =>
    tempoSaddleMap_analytic (ha z hz)
  deriv := fun z hz =>
    tempoSaddleMap_hasDerivAt (ha z hz)
  close := hnear

/-- Unique small branch on a common disk,
including the quantitative O(w) estimate. -/
theorem tempoSaddle_small_branch
    (H : ℂ → ℂ) (r : ℝ)
    (hr : 0 < r)
    (h0 : (1 / 2 : ℝ) ≤ ‖H 0‖)
    (ha : ∀ z ∈ closedBall (0 : ℂ) r,
      AnalyticAt ℂ H (z ^ 2))
    (hnear : ∀ z ∈ closedBall (0 : ℂ) r,
      ‖tempoSaddleMapDeriv H z - H 0‖ ≤
        (1 / 8 : ℝ) * ‖H 0‖)
    (w : ℂ)
    (hw : ‖w‖ ≤ (7 / 16 : ℝ) * r) :
    ∃! z : ℂ,
      z ∈ closedBall (0 : ℂ) r ∧
      tempoSaddleMap H z = w ∧
      (7 / 16 : ℝ) * ‖z‖ ≤ ‖w‖ := by

  let D :=
    tempoSaddleInverseData H r hr h0 ha hnear

  have hm : (7 / 16 : ℝ) ≤ D.m := by
    change (7 / 16 : ℝ) ≤
      (1 - 1 / 8) * ‖H 0‖
    linarith only [h0]

  have hrad : (7 / 16 : ℝ) * r ≤ D.imageRadius := by
    have hh := D.imageRadius_uniform_lower
      (r := r) (a := 1 / 2)
      hr.le (by norm_num)
      (show r ≤ D.R from le_rfl)
      (show (1 / 2 : ℝ) ≤ ‖D.A‖ from h0)
    linarith only [hh]

  have hw' : w ∈ closedBall
      (0 : ℂ) D.imageRadius := by
    rw [mem_closedBall, dist_zero_right]
    exact hw.trans hrad

  obtain ⟨z, hz, huniq⟩ :=
    D.exists_unique_preimage hw'

  have hz0 : (0 : ℂ) ∈ closedBall D.center D.R :=
    mem_closedBall_self hr.le

  have heq : tempoSaddleMap H z = w :=
    hz.2

  have hdist := (D.biLipschitz hz0 hz.1).1

  change D.m * ‖z - 0‖ ≤
    ‖tempoSaddleMap H z - tempoSaddleMap H 0‖
    at hdist

  simp only [heq, tempoSaddleMap_zero,
    sub_zero] at hdist

  have hsmall : (7 / 16 : ℝ) * ‖z‖ ≤ ‖w‖ :=
    (mul_le_mul_of_nonneg_right
      hm (norm_nonneg _)).trans hdist

  refine ⟨z, ⟨hz.1, heq, hsmall⟩, ?_⟩

  intro y hy
  exact huniq y ⟨hy.1, hy.2.1⟩

/-- Stability of the selected root under simultaneous
changes of the target and of the multiplier.

Only H1 needs the inverse-chart estimate here.
The second root is given explicitly. -/
theorem tempoSaddle_parameter_stability
    (H1 H2 : ℂ → ℂ) (r : ℝ)
    (hr : 0 < r)
    (h0 : (1 / 2 : ℝ) ≤ ‖H1 0‖)
    (ha : ∀ z ∈ closedBall (0 : ℂ) r,
      AnalyticAt ℂ H1 (z ^ 2))
    (hnear : ∀ z ∈ closedBall (0 : ℂ) r,
      ‖tempoSaddleMapDeriv H1 z - H1 0‖ ≤
        (1 / 8 : ℝ) * ‖H1 0‖)
    {z1 z2 w1 w2 : ℂ}
    (hz1 : z1 ∈ closedBall (0 : ℂ) r)
    (hz2 : z2 ∈ closedBall (0 : ℂ) r)
    (heq1 : tempoSaddleMap H1 z1 = w1)
    (heq2 : tempoSaddleMap H2 z2 = w2) :
    (7 / 16 : ℝ) * ‖z1 - z2‖ ≤
      ‖w1 - w2‖ +
        ‖z2‖ * ‖H2 (z2 ^ 2) - H1 (z2 ^ 2)‖ := by

  let D :=
    tempoSaddleInverseData H1 r hr h0 ha hnear

  have hm : (7 / 16 : ℝ) ≤ D.m := by
    change (7 / 16 : ℝ) ≤
      (1 - 1 / 8) * ‖H1 0‖
    linarith only [h0]

  have hd := (D.biLipschitz hz2 hz1).1

  change D.m * ‖z1 - z2‖ ≤
    ‖tempoSaddleMap H1 z1 -
      tempoSaddleMap H1 z2‖ at hd

  rw [heq1] at hd

  have he :
      w1 - tempoSaddleMap H1 z2 =
        (w1 - w2) +
          z2 * (H2 (z2 ^ 2) - H1 (z2 ^ 2)) := by
    rw [← heq2]
    unfold tempoSaddleMap
    ring

  rw [he] at hd

  calc
    _ ≤ D.m * ‖z1 - z2‖ :=
      mul_le_mul_of_nonneg_right
        hm (norm_nonneg _)
    _ ≤ _ := hd
    _ ≤ _ := by
      simpa only [norm_mul] using
        norm_add_le (w1 - w2)
          (z2 * (H2 (z2 ^ 2) - H1 (z2 ^ 2)))

end

end Nuttall.DeficitII
