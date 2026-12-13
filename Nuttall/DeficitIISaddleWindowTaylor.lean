import Nuttall.DeficitIISaddleLocalWindow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- Quadratic Taylor remainder with an explicit
uniform third derivative bound. -/
theorem tempoSaddle_taylor_from_jet
    (F F1 F2 F3 : ℂ → ℂ)
    {c t : ℂ} {r L : ℝ}
    (hL : 0 ≤ L)
    (ht : t ∈ closedBall c r)
    (hstat : F1 c = 0)
    (hd1 : ∀ u ∈ closedBall c r,
      HasDerivAt F (F1 u) u)
    (hd2 : ∀ u ∈ closedBall c r,
      HasDerivAt F1 (F2 u) u)
    (hd3 : ∀ u ∈ closedBall c r,
      HasDerivAt F2 (F3 u) u)
    (hbound : ∀ u ∈ closedBall c r,
      ‖F3 u‖ ≤ L) :
    ‖F t - F c - (t - c) ^ 2 / 2 * F2 c‖
      ≤ L * ‖t - c‖ ^ 3 := by

  let d := ‖t - c‖
  let D := closedBall c d

  have hd0 : 0 ≤ d := norm_nonneg _

  have hdr : d ≤ r := by
    simpa [d, mem_closedBall, dist_eq_norm] using ht

  have hsub : D ⊆ closedBall c r :=
    closedBall_subset_closedBall hdr

  have hc : c ∈ D := mem_closedBall_self hd0

  have htD : t ∈ D := by
    simp [D, d, mem_closedBall, dist_eq_norm]

  have hconv : Convex ℝ D :=
    convex_closedBall c d

  have hnormD (u : ℂ) (hu : u ∈ D) :
      ‖u - c‖ ≤ d := by
    simpa [D, mem_closedBall, dist_eq_norm] using hu

  have hF2 (u : ℂ) (hu : u ∈ D) :
      ‖F2 u - F2 c‖ ≤ L * d := by

    have hh :=
      hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv =>
          (hd3 v (hsub hv)).hasDerivWithinAt)
        (fun v hv => hbound v (hsub hv))
        hc hu

    exact hh.trans
      (mul_le_mul_of_nonneg_left (hnormD u hu) hL)

  let G1 (u : ℂ) :=
    F1 u - (u - c) * F2 c

  have hG1 (u : ℂ) (hu : u ∈ D) :
      HasDerivAt G1 (F2 u - F2 c) u := by

    have hlin :
        HasDerivAt (fun v : ℂ => (v - c) * F2 c)
          (F2 c) u := by
      simpa using
        ((hasDerivAt_id' u).sub_const c).mul_const (F2 c)

    exact (hd2 u (hsub hu)).sub hlin

  have hG1zero : G1 c = 0 := by
    simp [G1, hstat]

  have hG1bound (u : ℂ) (hu : u ∈ D) :
      ‖G1 u‖ ≤ L * d * d := by

    have hh :=
      hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv => (hG1 v hv).hasDerivWithinAt)
        hF2 hc hu

    rw [hG1zero, sub_zero] at hh

    exact hh.trans
      (mul_le_mul_of_nonneg_left
        (hnormD u hu) (mul_nonneg hL hd0))

  let G (u : ℂ) :=
    F u - (u - c) ^ 2 / 2 * F2 c

  have hG (u : ℂ) (hu : u ∈ D) :
      HasDerivAt G (G1 u) u := by

    have hpoly :
        HasDerivAt
          (fun v : ℂ => (v - c) ^ 2 / 2 * F2 c)
          ((u - c) * F2 c) u := by

      convert
        (((((hasDerivAt_id' u).sub_const c).pow 2).div_const (2 : ℂ)).mul_const (F2 c))
        using 1 <;> norm_num <;> ring

    exact (hd1 u (hsub hu)).sub hpoly

  have hh :=
    hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hG v hv).hasDerivWithinAt)
      hG1bound hc htD

  have heq :
      G t - G c =
        F t - F c - (t - c) ^ 2 / 2 * F2 c := by
    simp [G] <;> ring

  rw [heq] at hh

  calc
    _ ≤ L * d * d * ‖t - c‖ := hh
    _ = _ := by unfold d; ring

/-- Exact scaling of the cubic remainder on the
q^(-2/5) window. -/
theorem tempoSaddle_q_window_remainder
    {q C s : ℝ} {R : ℂ}
    (hq : 0 < q)
    (hC : 0 ≤ C)
    (hs : |s| ≤ q ^ (-2 / 5 : ℝ))
    (hR : ‖R‖ ≤ C * |s| ^ 3) :
    ‖(q : ℂ) * R‖ ≤ C * q ^ (-1 / 5 : ℝ) := by

  have hpow :
      q * (q ^ (-2 / 5 : ℝ)) ^ (3 : ℕ) =
        q ^ (-1 / 5 : ℝ) := by
    calc
      _ = q ^ (1 : ℝ) *
          q ^ ((-2 / 5 : ℝ) * 3) := by
        rw [Real.rpow_one,
          Real.rpow_mul hq.le]
        exact congrArg (fun y : ℝ => q * y) (by
          simpa using (Real.rpow_natCast (q ^ (-2 / 5 : ℝ)) 3).symm)
      _ = q ^ (1 + (-2 / 5 : ℝ) * 3) :=
        (Real.rpow_add hq _ _).symm
      _ = _ := by norm_num

  rw [Complex.norm_mul,
    Complex.norm_of_nonneg hq.le]

  calc
    _ ≤ q * (C * |s| ^ 3) :=
      mul_le_mul_of_nonneg_left hR hq.le
    _ ≤ q * (C * (q ^ (-2 / 5 : ℝ)) ^ 3) := by
      gcongr
    _ = C * (q * (q ^ (-2 / 5 : ℝ)) ^ 3) := by ring
    _ = _ := by rw [hpow]

/-- Every fixed logarithmic loss is absorbed by
every positive power of q. -/
theorem tempoSaddle_log_window_vanish
    (m : ℕ) {alpha : ℝ}
    (ha : 0 < alpha) :
    Tendsto
      (fun q : ℝ => Real.log q ^ m / q ^ alpha)
      atTop (𝓝 0) := by

  simpa only [Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop
      (m : ℝ) ha).tendsto_div_nhds_zero

end

end Nuttall.DeficitII
