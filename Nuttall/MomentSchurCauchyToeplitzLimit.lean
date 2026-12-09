import Nuttall.MomentCauchyDenominatorLimit
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Complex.Basic

namespace Nuttall

open scoped Topology
open Filter Matrix

def cauchyToeplitzDet (n r : ℕ) (a : ℤ → ℂ) : ℂ :=
  (Matrix.of (fun i j : Fin r => a ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)))).det

theorem tendsto_cauchyToeplitzDet {ι : Type*} {l : Filter ι} {n r : ℕ}
    {a : ι → ℤ → ℂ} {a₀ : ℤ → ℂ}
    (h : ∀ j, Tendsto (fun u => a u j) l (𝓝 (a₀ j))) :
    Tendsto (fun u => cauchyToeplitzDet n r (a u)) l (𝓝 (cauchyToeplitzDet n r a₀)) := by
  let B (b : ℤ → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of (fun i j => b ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)))
  have HD : Continuous (Matrix.det : Matrix (Fin r) (Fin r) ℂ → ℂ) :=
    (continuous_id : Continuous (id : Matrix (Fin r) (Fin r) ℂ →
      Matrix (Fin r) (Fin r) ℂ)).matrix_det
  change Tendsto (fun u => (B (a u)).det) l (𝓝 (B a₀).det)
  apply HD.continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact h ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ))

/-- The normalized finite determinant has a uniform error relative
to the comparison denominator. At a positive real normalization,
the sign of the limiting real part survives removal of the scale. -/
theorem cauchyToeplitz_realPart_pos_of_limits {ι : Type*} {l : Filter ι} [l.NeBot]
    {n r : ℕ} {a : ι → ℤ → ℂ} {a₀ : ℤ → ℂ} {D : ι → ℂ}
    {scale D₀ q M : ℝ} (hscale : 0<scale)
    (hCoeff : ∀ j, Tendsto (fun u => a u j) l (𝓝 (a₀ j)))
    (hD : Tendsto D l (𝓝 (D₀:ℂ))) (hD₀ : 0<D₀)
    (hq : q<1) (hr : 12*M/(1-q)^2 < ((r+1:ℕ):ℝ))
    (h : ∀ᶠ u in l, ‖(scale:ℂ)⁻¹*cauchyToeplitzDet n r (a u)-(D u)⁻¹‖ ≤
      ‖(D u)⁻¹‖*Real.exp (-((r+1:ℕ):ℝ)*(1-q)/3+4*M/(1-q))) :
    0<(cauchyToeplitzDet n r a₀).re := by
  have H := cauchy_realPart_pos_of_denominator_limit
    ((tendsto_cauchyToeplitzDet (n:=n) (r:=r) hCoeff).const_mul ((scale:ℂ)⁻¹))
    hD hD₀ hq hr h
  rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at H
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hscale)).mp H

#print axioms tendsto_cauchyToeplitzDet
#print axioms cauchyToeplitz_realPart_pos_of_limits

end Nuttall
