import Nuttall.DeficitIMellinWeight

/-! Exact rescaling of the full Mellin integral and the physical Wronskian. -/
namespace Nuttall.DeficitI

open Complex MeasureTheory LimitTwo
noncomputable section

def mellinNormalizer (q : ℕ) (d : ℝ) : ℝ :=
  Real.sqrt (2*Real.pi) * d ^ ((11:ℝ)/4 - 2*q) /
    (8 * (4:ℝ)^((3:ℝ)/4) * Real.pi^((1:ℝ)/4))

theorem mellinNormalizer_pos (q : ℕ) {d : ℝ} (hd : 0 < d) : 0 < mellinNormalizer q d := by
  unfold mellinNormalizer
  positivity [Real.pi_pos]

/-- Pullback of the whole physical weight under z = d w, including the Jacobian and K_q. -/
def scaledMellinWeight (q : ℕ) (t d : ℝ) (w : ℂ) : ℂ :=
  ((d / mellinNormalizer q d : ℝ) : ℂ) *
    mellinWeight (2*q) (d*w) * Complex.exp (-(d*w) * (t : ℂ))

def mellinMoment (q j : ℕ) (t c d : ℝ) : ℂ :=
  (1/(2*Real.pi) : ℝ) • ∫ y : ℝ,
    let w := mellinLinePoint (c/d) y
    w^j * scaledMellinWeight q t d w

theorem iteratedDeriv_psi_eq_mellinMoment {c d : ℝ} (hc : 1 < c) (hd : 0 < d)
    (q j : ℕ) (t : ℝ) :
    Complex.ofReal (iteratedDeriv j (psi (2*q)) t) =
      (mellinNormalizer q d : ℂ) * (-(d : ℂ))^j * mellinMoment q j t c d := by
  let A (y : ℝ) : ℂ := let z := mellinLinePoint c y
    (-z)^j * mellinWeight (2*q) z * Complex.exp (-z*(t:ℂ))
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hs (y : ℝ) : mellinLinePoint c (d*y) = (d:ℂ)*mellinLinePoint (c/d) y := by
    unfold mellinLinePoint
    push_cast
    field_simp [hdC]
    <;> ring
  let K := mellinNormalizer q d
  have hK : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mellinNormalizer_pos q hd).ne'
  have he (y : ℝ) : (d:ℂ)*A (d*y) = (K:ℂ)*(-(d:ℂ))^j *
      ((mellinLinePoint (c/d) y)^j * scaledMellinWeight q t d (mellinLinePoint (c/d) y)) := by
    dsimp only [A]
    rw [hs, ← neg_mul, mul_pow]
    unfold scaledMellinWeight
    change _ = (K:ℂ)*_ * (_ * (((d/K : ℝ) : ℂ) * _ * _))
    push_cast
    field_simp
    <;> ring
  rw [iteratedDeriv_psi_eq_mellinWeight hc]
  change (1/(2*Real.pi):ℝ) • (∫ y : ℝ, A y) = _
  have hscale : (∫ y : ℝ, (d:ℂ)*A (d*y)) = ∫ y : ℝ, A y := by
    rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hd),
      Algebra.smul_def]
    change (d : ℂ) * (((d⁻¹ : ℝ) : ℂ) * (∫ y : ℝ, A y)) = _
    rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hdC, one_mul]
  rw [← hscale]
  simp only [he, integral_const_mul, mellinMoment, Algebra.smul_def]
  ring

theorem wronskian_eq_zero_iff_mellinMoment_det_eq_zero {c d : ℝ} (hc : 1 < c) (hd : 0 < d)
    (q p : ℕ) (t : ℝ) :
    wronskian (psi (2*q)) p t = 0 ↔
      (Matrix.of fun i j : Fin p => mellinMoment q (i.val+j.val) t c d).det = 0 := by
  let M := Matrix.of fun i j : Fin p => mellinMoment q (i.val+j.val) t c d
  let H := Matrix.of fun i j : Fin p => iteratedDeriv (i.val+j.val) (psi (2*q)) t
  let K : ℂ := mellinNormalizer q d
  let s (i : Fin p) : ℂ := (-(d:ℂ))^i.val
  have hs (i : Fin p) : s i ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hd.ne'))
  have hK : K ≠ 0 := Complex.ofReal_ne_zero.mpr (mellinNormalizer_pos q hd).ne'
  have h : H.map Complex.ofRealHom = Matrix.diagonal (fun i => K*s i) * M * Matrix.diagonal s := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (↑(iteratedDeriv (i.val+j.val) (psi (2*q)) t) : ℂ) =
      (K * s i) * mellinMoment q (i.val+j.val) t c d * s j
    rw [iteratedDeriv_psi_eq_mellinMoment hc hd, pow_add]
    dsimp [K, s]
    ring
  change H.det = 0 ↔ M.det = 0
  rw [← Complex.ofReal_eq_zero]
  change Complex.ofRealHom H.det = 0 ↔ _
  rw [RingHom.map_det]
  change (H.map Complex.ofRealHom).det = 0 ↔ M.det = 0
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  simp [Finset.prod_ne_zero_iff.mpr (fun i _ => hs i),
    Finset.prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero hK (hs i))]

end
end Nuttall.DeficitI

