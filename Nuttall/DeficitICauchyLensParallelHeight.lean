import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitILensEndpointJoins

/-! Quantitative physical height coordinate on the horizontal model-line
portion, after the angular turn, in the certified inverse disk. -/

namespace Nuttall.DeficitI
open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar

noncomputable section

/-- Only the horizontal model line has this signed physical height
control. The angular turning interval is not covered by this statement. -/
theorem d8PhysicalParallelLens_signedHeight_increment
    {q : Scales} {A : ℂ} {F FPrime FSecond Z ZPrime : ℂ → ℂ} {σ : ℝ}
    (D : Chart q A F FPrime FSecond Z ZPrime σ)
    (upper : Bool) {m lo hi r t : ℝ} (hm : 0 ≤ m) (hlo : m < lo)
    (hCap : hi ≤ q.S)
    (hr : r ∈ Icc lo hi) (ht : t ∈ Icc lo hi) (hrt : r ≤ t) :
    q.my * (t - r) ≤ (-σ) *
      ((Z (lensHorizontal m upper t)).im - (Z (lensHorizontal m upper r)).im) := by
  have hDisk (s : ℝ) (hs : s ∈ Icc lo hi) :
      lensHorizontal m upper s ∈ closedBall (0 : ℂ) q.S := by
    have hm' : m < s := hlo.trans_le hs.1
    have hnorm : ‖lensHorizontal m upper s‖ = s := by
      rw [← lensBeta_polar_eq_horizontal m s upper hm hm']
      exact lensPoint_norm s upper _ (hm.trans_lt hm').le
    simpa only [Metric.mem_closedBall, dist_zero_right, hnorm] using hs.2.trans hCap
  let G (s : ℝ) := (-σ) * (Z (lensHorizontal m upper s)).im - q.my * s
  let α (s : ℝ) := s / Real.sqrt (s ^ 2 - m ^ 2)
  have hD (s : ℝ) (hs : s ∈ Icc lo hi) : HasDerivAt G
      (α s * (σ * (ZPrime (lensHorizontal m upper s)).im) - q.my) s := by
    have H := (D.inverse _ (hDisk s hs)).1.scomp s
      (lensHorizontal_jet m s upper hm (hlo.trans_le hs.1)).1
    have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s H
    have hC := (H'.const_mul (-σ)).sub ((hasDerivAt_id' s).const_mul q.my)
    convert hC using 1
    · simp [G, Function.comp_def, Pi.sub_def]
    · simp [α, lensHorizontalD, smul_eq_mul, Complex.mul_im, Complex.imCLM_apply,
        neg_div] <;> ring
  have ha (s : ℝ) (hs : s ∈ Icc lo hi) : 1 ≤ α s := by
    have hm' : m < s := hlo.trans_le hs.1
    have hS : 0 < s := hm.trans_lt hm'
    have hRad : 0 < s^2-m^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hm') (show 0 < s+m by linarith)]
    have hDen : 0 < Real.sqrt (s^2-m^2) := Real.sqrt_pos.mpr hRad
    refine (le_div_iff₀ hDen).2 ?_
    rw [one_mul]
    exact (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg m] :
      s ^ 2-m^2 ≤ s^2)).trans_eq (Real.sqrt_sq hS.le)
  have hM : MonotoneOn G (Icc lo hi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc lo hi)
      (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
    · intro s hs
      exact (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Icc lo hi := interior_subset hs
      rw [(hD s hs').deriv]
      have hv := D.vertical (hDisk s hs')
      exact sub_nonneg.mpr (by
        calc
          q.my = 1 * q.my := (one_mul _).symm
          _ ≤ α s * (σ * (ZPrime (lensHorizontal m upper s)).im) :=
            mul_le_mul (ha s hs') hv q.my_pos.le (by linarith only [ha s hs']))
  have H := hM hr ht hrt
  dsimp only [G] at H
  linarith only [H]

/-- The same height slope also bounds the actual physical chord. This
gives positive gaps at interiors of disjoint height strips, but does
not assert a positive uniform lower bound at a shared endpoint. -/
theorem d8PhysicalParallelLens_chord_increment
    {q : Scales} {A : ℂ} {F FPrime FSecond Z ZPrime : ℂ → ℂ} {σ : ℝ}
    (D : Chart q A F FPrime FSecond Z ZPrime σ)
    (upper : Bool) {m lo hi r t : ℝ} (hm : 0 ≤ m) (hlo : m < lo) (hCap : hi ≤ q.S)
    (hr : r ∈ Icc lo hi) (ht : t ∈ Icc lo hi) (hrt : r ≤ t) :
    q.my * (t - r) ≤ ‖Z (lensHorizontal m upper t) - Z (lensHorizontal m upper r)‖ := by
  let u := Z (lensHorizontal m upper t) - Z (lensHorizontal m upper r)
  have H := d8PhysicalParallelLens_signedHeight_increment D upper hm hlo hCap hr ht hrt
  change q.my * (t - r) ≤ (-σ) * u.im at H
  refine H.trans (?_ : (-σ) * u.im ≤ ‖u‖)
  rcases D.sign with h | h <;> rw [h]
  · simpa only [neg_one_mul] using (neg_le_abs u.im).trans (Complex.abs_im_le_norm u)
  · simpa only [neg_neg, one_mul] using (le_abs_self u.im).trans (Complex.abs_im_le_norm u)

end
end Nuttall.DeficitI

