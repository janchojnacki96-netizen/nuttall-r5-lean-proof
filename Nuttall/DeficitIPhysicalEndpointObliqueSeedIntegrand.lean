import Nuttall.DeficitIEndpointMultiplier

namespace Nuttall.DeficitI
open Complex
noncomputable section

/-- Exact scalar cancellation for an affine term of the physical
endpoint multiplier. The derivative points in the dispersive
direction t, and its imaginary denominator is y=t*b. -/
theorem physical_endpoint_multiplier_oblique_seed_integrand
    (x y t b : ℝ) (hY : y=t*b)
    (hNe : (⟨x,y⟩ : ℂ)≠0) :
    let U := (⟨x,y⟩ : ℂ)⁻¹
    let V := -(t:ℂ)*U^2
    2*b*(V.re+V.im)+2*U.im+U.re =
      x*((x-2*y)^2+y^2)/(x^2+y^2)^2 := by
  intro U V
  let D := x^2+y^2
  have hD : D≠0 := by
    have hpos := Complex.normSq_pos.mpr hNe
    rw [Complex.normSq_apply] at hpos
    dsimp only [D]
    change 0 < x*x+y*y at hpos
    nlinarith only [hpos]
  have hUr : U.re=x/D := by
    rw [Complex.inv_re,Complex.normSq_apply]
    change x/(x*x+y*y)=x/D
    congr 1
    dsimp only [D]
    ring
  have hUi : U.im= -y/D := by
    rw [Complex.inv_im,Complex.normSq_apply]
    change (-y)/(x*x+y*y)=(-y)/D
    congr 1
    dsimp only [D]
    ring
  have hVr : V.re= -t*((x/D)^2-((-y)/D)^2) := by
    simp only [V,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      neg_zero,zero_mul,sub_zero,pow_two,hUr,hUi]
  have hVi : V.im= -t*(2*(x/D)*((-y)/D)) := by
    simp only [V,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      neg_zero,zero_mul,add_zero,pow_two,hUr,hUi]
    ring
  rw [hVr,hVi,hUr,hUi]
  change 2*b*(-t*((x/D)^2-((-y)/D)^2)+ -t*(2*(x/D)*((-y)/D)))+
    2*((-y)/D)+x/D = x*((x-2*y)^2+y^2)/D^2
  field_simp [hD]
  dsimp only [D]
  rw [hY]
  ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_endpoint_multiplier_oblique_seed_integrand
