import Nuttall.DeficitIISaddleGaussianPhysicalReflection
import Nuttall.DeficitIISaddleMassReflection

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI TruncatedDeformation
open Nuttall.DeficitI.PhysicalPhaseAdapter
open scoped ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- The two actual upward correction-contour windows have conjugate
masses. No sign change enters from the differential normalization. -/
theorem d97_literal_window_mass_conj
    (q p : ℕ) {a b u h R lam e x y : ℝ} {χ : ℝ → ℝ}
    (hq : 0 < q) (he : 0 < e) (hu : 0 < u) (hb : 0 < b)
    (hx : 0 < x) (hp : (q:ℝ)*lam = (p:ℝ))
    (hχ : ∀ t ∈ Icc (-b) b, χ (-t) = χ t)
    (hlo : χ (-b) + e^6 ≤ x) (hhi : χ b + e^6 ≤ x)
    (hgap : b + c13Width (q:ℝ) < y) :
    let ν := c14GlobalDensity q e b x χ (c18LiteralG a b u h R lam e χ)
      (calibratedMellinLevel a u h R lam e)
    c8Mass volume ν (c14Window q (-y)) =
      conj (c8Mass volume ν (c14Window q y)) := by
  intro ν
  let G := c18LiteralG a b u h R lam e χ
  let ell := calibratedMellinLevel a u h R lam e
  let φ := c18LiteralPhi a b u h R lam e χ
  let W := c13Width (q:ℝ)
  have hW : 0 ≤ W := sq_nonneg (c13Scale (q:ℝ))
  have hr := c14_two_windows q e b x y χ G ell hb.le hlo hhi hgap
  have hpMass : c8Mass volume ν (c14Window q y) =
      c13Mass q e φ (cartPoint x y) := (hr y (.inl rfl)).1
  have hnMass : c8Mass volume ν (c14Window q (-y)) =
      c13Mass q e φ (cartPoint x (-y)) := (hr (-y) (.inr rfl)).1
  rw [hpMass, hnMass]
  unfold c13Mass
  apply c12_window_reflection W hW
  intro s hs
  change -W ≤ s ∧ s ≤ W at hs
  let w := c13Vertical (cartPoint x y) (-s)
  have hre : w.re = x := by simp [w, c13Vertical, cartPoint, Complex.add_re, Complex.mul_re]
  have him : w.im = y-s := by
    simp [w, c13Vertical, cartPoint, Complex.add_im, Complex.mul_im, sub_eq_add_neg]
  have hy : b < w.im := by
    rw [him]
    change b + W < y at hgap
    linarith only [hs.2,hgap]
  have ha : w ≠ cartPoint a b := by
    intro ht
    have := congrArg Complex.im ht
    simp [cartPoint, Complex.add_im, Complex.mul_im] at this
    linarith only [this,hy]
  have hb' : w ≠ cartPoint a (-b) := by
    intro ht
    have := congrArg Complex.im ht
    simp [cartPoint, Complex.add_im, Complex.mul_im] at this
    linarith only [this,hy,hb]
  have hv : c13Vertical (cartPoint x (-y)) s = conj w := by
    apply Complex.ext
    · simp [w, c13Vertical, cartPoint, Complex.add_re, Complex.mul_re]
    · simp [w, c13Vertical, cartPoint, Complex.add_im, Complex.mul_im]
      <;> ring
  have hw := d95_literal_C13_weight_conj q p (h:=h) (R:=R) hq he hu hb
    (show w.im ≠ 0 by linarith only [hy,hb])
    (hre.symm ▸ hx) hp hχ ha hb'
  have hj : conj (Complex.I / tempoContourDen) = Complex.I / tempoContourDen :=
    c12_jacobian_real
  unfold c13Density tempoContourDensity
  change Complex.I * c13RHWeight q e φ (c13Vertical (cartPoint x (-y)) s) /
    tempoContourDen = conj (Complex.I * c13RHWeight q e φ w / tempoContourDen)
  rw [hv, show c13RHWeight q e φ (conj w) = conj (c13RHWeight q e φ w) from hw]
  let V := c13RHWeight q e φ w
  change Complex.I * conj V / tempoContourDen = conj (Complex.I * V / tempoContourDen)
  calc
    _ = (Complex.I / tempoContourDen) * conj V := by ring
    _ = conj ((Complex.I / tempoContourDen) * V) := by rw [map_mul, hj]
    _ = _ := by congr 1 <;> ring

end

end Nuttall.DeficitII
