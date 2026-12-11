import Nuttall.DeficitICurvedRoot
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Set TruncatedDeformation CurvedQuarterRoot CurvedRoot
open scoped ComplexConjugate
noncomputable section

private theorem conj_cartPoint_height (a y : ℝ) :
    conj (cartPoint a y) = cartPoint a (-y) := by
  apply Complex.ext <;> simp [cartPoint_re,cartPoint_im]

/-- Reversing the endpoints in the ratio introduces a reciprocal.
No quarter-root or logarithm is involved here. -/
theorem cutRatio_exterior_reflection (a b : ℝ) (w : ℂ) :
    cutRatio a b (conj w) = (conj (cutRatio a b w))⁻¹ := by
  unfold cutRatio
  rw [map_div₀, map_sub, map_sub, conj_cartPoint_height, conj_cartPoint_height,
    neg_neg, inv_div]

private theorem cutRatio_arg_ne_pi_upper {a b : ℝ} {w : ℂ}
    (hb : 0 < b) (hw : b < w.im) : (cutRatio a b w).arg ≠ Real.pi := by
  have hB : w - cartPoint a (-b) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im (sub_eq_zero.mp he)
    rw [cartPoint_im] at hi
    linarith only [hb,hw,hi]
  have hN : 0 < Complex.normSq (w - cartPoint a (-b)) :=
    Complex.normSq_pos.mpr hB
  intro harg
  obtain ⟨hr,hi⟩ := Complex.arg_eq_pi_iff.mp harg
  rw [cutRatio_im] at hi
  have hn : 2*b*(a-w.re) = 0 := (div_eq_zero_iff.mp hi).resolve_right hN.ne'
  have hx : a-w.re = 0 := (mul_eq_zero.mp hn).resolve_left (by positivity)
  have hx' : w.re = a := by linarith only [hx]
  rw [cutRatio_re_on_vertical hx'] at hr
  have hp : 0 < (w.im-b)*(w.im+b) / Complex.normSq (w-cartPoint a (-b)) :=
    div_pos (mul_pos (by linarith only [hw]) (by linarith only [hw,hb])) hN
  exact (not_lt_of_ge hp.le) hr

/-- Actual selected fourth root on the complete open exterior strip.
Both the original and reflected point use the principal cut formula. -/
theorem curvedGamma_upper_exterior_reflection {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b) (hw : b < w.im) :
    curvedGamma a b χ (conj w) = (conj (curvedGamma a b χ w))⁻¹ := by
  have hw₁ : w ∉ oldSlit a b := fun hs => (not_lt_of_ge hw.le) hs.2.2
  have hw₂ : w ∉ betweenCuts a b χ := fun hs => (not_lt_of_ge hw.le) hs.1.2
  have hl : (conj w).im < -b := by rw [Complex.conj_im]; linarith only [hw]
  have hl₁ : conj w ∉ oldSlit a b := fun hs => (not_lt_of_ge hl.le) hs.2.1
  have hl₂ : conj w ∉ betweenCuts a b χ := fun hs => (not_lt_of_ge hl.le) hs.1.1
  have harg := cutRatio_arg_ne_pi_upper (a:=a) hb hw
  have harg' : (conj (cutRatio a b w)).arg ≠ Real.pi := by
    intro H
    obtain ⟨hr,hi⟩ := Complex.arg_eq_pi_iff.mp H
    exact harg (Complex.arg_eq_pi_iff.mpr
      ⟨by simpa only [Complex.conj_re] using hr,
       neg_eq_zero.mp (by simpa only [Complex.conj_im] using hi)⟩)
  rw [gamma_outside_cuts hb hl₁ hl₂, gamma_outside_cuts hb hw₁ hw₂,
    cutRatio_exterior_reflection]
  unfold principalQuarter
  rw [Complex.log_inv _ harg', Complex.log_conj _ harg, neg_div, Complex.exp_neg,
    ← Complex.exp_conj]
  simp [map_div₀, Complex.conj_ofNat]

/-- Actual selected outer root, not merely its square, at conjugate
points on the exterior. In particular this holds on open neighborhoods
of the two ordinary vertical seams, not only at one anchor. -/
theorem curvedRoot_upper_exterior_reflection {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b) (hw : b < w.im) :
    curvedRoot a b χ (conj w) = conj (curvedRoot a b χ w) := by
  have hA : w ≠ cartPoint a b := by
    intro H
    have H' := congrArg Complex.im H
    rw [cartPoint_im] at H'
    linarith only [hw,H']
  have hB : w ≠ cartPoint a (-b) := by
    intro H
    have H' := congrArg Complex.im H
    rw [cartPoint_im] at H'
    linarith only [hw,hb,H']
  let g := curvedGamma a b χ w
  let x := w-cartPoint a b
  let y := w-cartPoint a (-b)
  have hg : g ≠ 0 := curvedGamma_ne_zero a b χ w
  have hy : y ≠ 0 := sub_ne_zero.mpr hB
  have hfour : g^4 = x/y := curvedGamma_fourth hA hB
  have hx : x = g^4*y := (eq_div_iff hy).mp hfour |>.symm
  unfold curvedRoot
  rw [curvedGamma_upper_exterior_reflection hb hw, map_mul, map_pow]
  have hlin : conj w-cartPoint a (-b) = conj x := by
    simp only [x, map_sub, conj_cartPoint_height]
  rw [hlin]
  change conj x * ((conj g)⁻¹)^2 = conj y * (conj g)^2
  rw [hx, map_mul, map_pow]
  have hcg : conj g ≠ 0 := fun hz => hg (by simpa using congrArg (conj : ℂ → ℂ) hz)
  field_simp [hcg] <;> ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.cutRatio_exterior_reflection
#print axioms Nuttall.DeficitI.curvedGamma_upper_exterior_reflection
#print axioms Nuttall.DeficitI.curvedRoot_upper_exterior_reflection
