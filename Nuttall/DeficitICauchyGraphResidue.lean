import Nuttall.DeficitICauchyFiniteFaceFlux
import Nuttall.DeficitITruncatedDeformation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Exact residue for a regular graph-strip detour. The left upward
edge uses log(-(z-w)); all other edges use log(z-w). -/
namespace Nuttall.DeficitI
open Complex Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open scoped Interval
noncomputable section

private theorem log_neg_upper {z : ℂ} (hz : 0 < z.im) :
    log (-z) = log z - (Real.pi:ℂ)*I := by
  apply Complex.ext <;>
    simp [Complex.log_re,Complex.log_im,Complex.mul_re,Complex.mul_im,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]

private theorem log_neg_lower {z : ℂ} (hz : z.im < 0) :
    log (-z) = log z + (Real.pi:ℂ)*I := by
  apply Complex.ext <;>
    simp [Complex.log_re,Complex.log_im,Complex.mul_re,Complex.mul_im,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]

/-- A signed logarithm branch computes the exact integral of 1/(z-w)
along one regular path, without using any boundary trace theorem. -/
private theorem graph_log_path
    {a b : ℝ} {w σ : ℂ} {Z dZ : ℝ → ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt Z (dZ t) t)
    (hc : ContinuousOn dZ (uIcc a b))
    (hs : ∀ t ∈ uIcc a b, σ*(Z t-w) ∈ slitPlane) :
    (∫ t in a..b, dZ t*(Z t-w)⁻¹) =
      log (σ*(Z b-w))-log (σ*(Z a-w)) := by
  have hz : ∀ t ∈ uIcc a b, Z t-w ≠ 0 := by
    intro t ht he
    simpa [he,slitPlane] using hs t ht
  have hcont : ContinuousOn (fun t => Z t-w) (uIcc a b) :=
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt.sub continuousWithinAt_const)
  have hi : IntervalIntegrable (fun t => dZ t*(Z t-w)⁻¹) volume a b :=
    (hc.mul (hcont.inv₀ hz)).intervalIntegrable
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => log (σ*(Z t-w))) _ hi
  intro t ht
  have H := (Complex.hasDerivAt_log (hs t ht)).comp t (((hd t ht).sub_const w).const_mul σ)
  have he : (σ*(Z t-w))⁻¹*(σ*dZ t) = dZ t*(Z t-w)⁻¹ := by
    rcases hσ with rfl|rfl
    · simpa only [one_mul] using mul_comm ((Z t-w)⁻¹) (dZ t)
    · simpa only [neg_one_mul,inv_neg,neg_mul_neg] using mul_comm ((Z t-w)⁻¹) (dZ t)
  rw [he] at H
  exact H

/-- Positive residue when the target lies strictly between the two upward
graphs at its height. The left bank is subtracted in the positive boundary. -/
theorem graphStrip_inv_residue
    {a b : ℝ} {L R l r : ℝ → ℝ} {w : ℂ}
    (hlo : a < w.im) (hhi : w.im < b)
    (hLw : L w.im < w.re) (hRw : w.re < R w.im)
    (hDL : ∀ y ∈ Icc a b, HasDerivAt L (l y) y)
    (hDR : ∀ y ∈ Icc a b, HasDerivAt R (r y) y)
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b)) :
    let f := fun z : ℂ => (z-w)⁻¹
    graphHorizontal f a (L a) (R a) - graphHorizontal f b (L b) (R b) +
      graphUpward f a b R r - graphUpward f a b L l = 2*(Real.pi:ℂ)*I := by
  intro f
  have hab : a ≤ b := (hlo.trans hhi).le
  have hH (y : ℝ) (hy : y ≠ w.im) :
      graphHorizontal f y (L y) (R y) =
        log (cartPoint (R y) y-w)-log (cartPoint (L y) y-w) := by
    have H := graph_log_path (a := L y) (b := R y) (σ := 1) (w := w)
      (Z := fun x => cartPoint x y) (dZ := fun _ => 1) (Or.inl rfl)
      (fun x _ => horizontal_hasDerivAt y x) continuousOn_const
      (fun x _ => by
        right
        simpa only [one_mul,Complex.sub_im,cartPoint_im] using sub_ne_zero.mpr hy)
    simpa only [graphHorizontal,f,cartPoint,mul_comm I,one_mul] using H
  have hRight : graphUpward f a b R r =
      log (cartPoint (R b) b-w)-log (cartPoint (R a) a-w) := by
    have H := graph_log_path (a := a) (b := b) (σ := 1) (w := w)
      (Z := fun y => cartPoint (R y) y) (dZ := fun y => (r y:ℂ)+I) (Or.inl rfl)
      (fun y hy => graph_hasDerivAt (hDR y (by rwa [uIcc_of_le hab] at hy)))
      (by rw [uIcc_of_le hab]; exact (Complex.continuous_ofReal.comp_continuousOn hr).add continuousOn_const)
      (fun y _ => by
        by_cases hy : y = w.im
        · left
          simpa only [one_mul,Complex.sub_re,cartPoint_re,hy] using sub_pos.mpr hRw
        · right
          simpa only [one_mul,Complex.sub_im,cartPoint_im] using sub_ne_zero.mpr hy)
    simpa only [graphUpward,f,cartPoint,mul_comm I,one_mul] using H
  have hLeft : graphUpward f a b L l =
      log (-(cartPoint (L b) b-w))-log (-(cartPoint (L a) a-w)) := by
    have H := graph_log_path (a := a) (b := b) (σ := -1) (w := w)
      (Z := fun y => cartPoint (L y) y) (dZ := fun y => (l y:ℂ)+I) (Or.inr rfl)
      (fun y hy => graph_hasDerivAt (hDL y (by rwa [uIcc_of_le hab] at hy)))
      (by rw [uIcc_of_le hab]; exact (Complex.continuous_ofReal.comp_continuousOn hl).add continuousOn_const)
      (fun y _ => by
        by_cases hy : y = w.im
        · left
          simpa only [neg_one_mul,Complex.neg_re,Complex.sub_re,cartPoint_re,hy] using
            neg_pos.mpr (sub_neg.mpr hLw)
        · right
          simpa only [neg_one_mul,Complex.neg_im,Complex.sub_im,cartPoint_im] using
            neg_ne_zero.mpr (sub_ne_zero.mpr hy))
    simpa only [graphUpward,f,cartPoint,mul_comm I,neg_one_mul] using H
  have hb : 0 < (cartPoint (L b) b-w).im := by
    simpa only [Complex.sub_im,cartPoint_im] using sub_pos.mpr hhi
  have ha : (cartPoint (L a) a-w).im < 0 := by
    simpa only [Complex.sub_im,cartPoint_im] using sub_neg.mpr hlo
  rw [hH a hlo.ne,hH b hhi.ne',hRight,hLeft,log_neg_upper hb,log_neg_lower ha]
  ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.graphStrip_inv_residue
