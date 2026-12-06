import Nuttall.MomentSchurCauchyToeplitzLimit
import Nuttall.MomentSectorXiFactorLimit

namespace Nuttall

open scoped Topology
open Filter Matrix

/-- Normalized Taylor coefficients of centered xi in the squared
variable, with negative indices represented by zero. -/
noncomputable def cauchyXiMomentCoeff (j : ℤ) : ℂ :=
  if j < 0 then 0 else
    ((riemannXiEvenCoefficient j.toNat / riemannXiEvenCoefficient 0 : ℝ) : ℂ)

theorem cauchyXiMoment_det_re_eq (n r : ℕ) :
    (cauchyToeplitzDet n r cauchyXiMomentCoeff).re =
      (8 / riemannXiEvenCoefficient 0)^r * (4:ℝ)^(n*r) * thetaMomentDeterminant n r := by
  have coe_apply (x : ℝ) : Complex.ofRealHom x = (x : ℂ) := rfl
  let a (j : ℕ) := riemannXiEvenCoefficient j / riemannXiEvenCoefficient 0
  let B := shiftedToeplitzBlock a n r
  have E : (Matrix.of (fun i j : Fin r =>
      cauchyXiMomentCoeff ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)))) =
      Complex.ofRealHom.mapMatrix B := by
    ext i j
    simp only [B,shiftedToeplitzBlock,RingHom.mapMatrix_apply,Matrix.map_apply,
      Matrix.of_apply,coe_apply,cauchyXiMomentCoeff]
    by_cases h : i.val ≤ n+j.val
    · have h' : ¬ (n:ℤ)+(j.val:ℤ)-(i.val:ℤ)<0 := by omega
      have Eidx : ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)).toNat = n+j.val-i.val := by omega
      simp only [ite_eq_left h,ite_eq_right h',Eidx,a]
    · have h' : (n:ℤ)+(j.val:ℤ)-(i.val:ℤ)<0 := by omega
      simp only [ite_eq_right h,ite_eq_left h',Complex.ofReal_zero]
  have hB : a = fun j : ℕ => (8/riemannXiEvenCoefficient 0)*4^j*thetaEvenMoment (j:ℤ) := by
    funext j
    simp only [a,riemannXiEvenCoefficient,div_eq_mul_inv]
    ring
  unfold cauchyToeplitzDet
  rw [E,← Complex.ofRealHom.map_det,coe_apply,Complex.ofReal_re]
  unfold B
  rw [hB,shiftedToeplitzBlock_scaled_moments _ _ (by norm_num)]

/-- Reduce positivity of the actual moment determinant to the
relative estimate and the two genuine convergence assertions. -/
theorem thetaMomentDeterminant_pos_of_cauchyXi_limits {ι : Type*} {l : Filter ι} [l.NeBot]
    {n r : ℕ} {a : ι → ℤ → ℂ} {D : ι → ℂ}
    {scale D₀ q M : ℝ} (hscale : 0<scale)
    (hCoeff : ∀ j, Tendsto (fun u => a u j) l (𝓝 (cauchyXiMomentCoeff j)))
    (hD : Tendsto D l (𝓝 (D₀:ℂ))) (hD₀ : 0<D₀)
    (hq : q<1) (hr : 12*M/(1-q)^2 < ((r+1:ℕ):ℝ))
    (h : ∀ᶠ u in l, ‖(scale:ℂ)⁻¹*cauchyToeplitzDet n r (a u)-(D u)⁻¹‖ ≤
      ‖(D u)⁻¹‖*Real.exp (-((r+1:ℕ):ℝ)*(1-q)/3+4*M/(1-q))) :
    0<thetaMomentDeterminant n r := by
  have H := cauchyToeplitz_realPart_pos_of_limits hscale hCoeff hD hD₀ hq hr h
  rw [cauchyXiMoment_det_re_eq] at H
  have hscale' : 0 < (8 / riemannXiEvenCoefficient 0)^r * (4:ℝ)^(n*r) := by
    have := riemannXiEvenCoefficient_zero_pos
    positivity
  exact (mul_pos_iff_of_pos_left hscale').mp H

#print axioms cauchyXiMoment_det_re_eq
#print axioms thetaMomentDeterminant_pos_of_cauchyXi_limits

end Nuttall
