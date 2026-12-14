import Nuttall.DeficitIISaddleWindowTaylor

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- Complex Taylor remainder on a convex subset of the closed disk.
In particular the literal phase need only be identified on the physical segment. -/
theorem d77_taylor_on_convex_trace
    (F F1 F2 F3 : ℂ → ℂ)
    {c t : ℂ} {r L : ℝ}
    (K : Set ℂ) (hK : Convex ℝ K)
    (hcK : c ∈ K) (htK : t ∈ K)
    (hL : 0 ≤ L)
    (ht : t ∈ closedBall c r)
    (hstat : F1 c = 0)
    (hd1 : ∀ u ∈ K ∩ closedBall c r,
      HasDerivAt F (F1 u) u)
    (hd2 : ∀ u ∈ K ∩ closedBall c r,
      HasDerivAt F1 (F2 u) u)
    (hd3 : ∀ u ∈ K ∩ closedBall c r,
      HasDerivAt F2 (F3 u) u)
    (hbound : ∀ u ∈ K ∩ closedBall c r,
      ‖F3 u‖ ≤ L) :
    ‖F t - F c - (t - c) ^ 2 / 2 * F2 c‖
      ≤ L * ‖t - c‖ ^ 3 := by

  let d := ‖t - c‖
  let D := K ∩ closedBall c d

  have hd0 : 0 ≤ d := norm_nonneg _

  have hdr : d ≤ r := by
    simpa [d, mem_closedBall, dist_eq_norm] using ht

  have hsub : D ⊆ K ∩ closedBall c r :=
    fun _ hu => ⟨hu.1, closedBall_subset_closedBall hdr hu.2⟩

  have hc : c ∈ D := ⟨hcK, mem_closedBall_self hd0⟩

  have htD : t ∈ D := by
    exact ⟨htK, by simp [d, mem_closedBall, dist_eq_norm]⟩

  have hconv : Convex ℝ D :=
    hK.inter (convex_closedBall c d)

  have hnormD (u : ℂ) (hu : u ∈ D) :
      ‖u - c‖ ≤ d := by
    simpa [D, mem_closedBall, dist_eq_norm] using hu.2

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


end
end Nuttall.DeficitII
