import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Basic

namespace Nuttall.DeficitI
open Complex Set Metric
noncomputable section

/-- Two distinct physical circle centers give at most two intersection
points. This is used for the true Airy bank switch on a shrinking
node circle, with no assumption that either crossing is transverse. -/
theorem actual_circle_excisions_finite_reference_contacts
    {A w₀ : ℂ} (hc : A ≠ w₀) (ρ r : ℝ) :
    (sphere w₀ r ∩ sphere A ρ).Finite := by
  let d := A-w₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hc
  let s := r/‖d‖
  let t := ρ/‖d‖
  let x := (s^2-t^2+1)/2
  let Qplus := w₀+d*((x:ℂ)+(Real.sqrt (s^2-x^2):ℂ)*I)
  let Qminus := w₀+d*((x:ℂ)-(Real.sqrt (s^2-x^2):ℂ)*I)
  apply ((finite_singleton Qplus).union (finite_singleton Qminus)).subset
  intro z hz
  let ζ := (z-w₀)/d
  have h₁ : ‖ζ‖=s := by
    rw [show ζ=(z-w₀)/d from rfl,norm_div,← dist_eq_norm]
    exact congrArg (fun u => u/‖d‖) (mem_sphere.mp hz.1)
  have h₂ : ‖ζ-1‖=t := by
    have hEq : ζ-1=(z-A)/d := by
      change (z-w₀)/d-1=(z-A)/d
      field_simp [hd]
      unfold d
      ring
    rw [hEq,norm_div,← dist_eq_norm]
    exact congrArg (fun u => u/‖d‖) (mem_sphere.mp hz.2)
  have hs : ζ.re^2+ζ.im^2=s^2 := by
    rw [← h₁,Complex.sq_norm,Complex.normSq_apply]
    ring
  have ht : (ζ.re-1)^2+ζ.im^2=t^2 := by
    rw [← h₂,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,sub_zero]
    ring
  have hx : ζ.re=x := by unfold x; nlinarith only [hs,ht]
  have hySq : ζ.im^2=s^2-x^2 := by rw [hx] at hs; linarith
  have hy : |ζ.im|=Real.sqrt (s^2-x^2) := by
    rw [← hySq,Real.sqrt_sq_eq_abs]
  have hz' : z=w₀+d*ζ := by
    change z=w₀+d*((z-w₀)/d)
    field_simp [hd]
    ring
  by_cases hp : 0 ≤ ζ.im
  · left
    apply mem_singleton_iff.mpr
    rw [abs_of_nonneg hp] at hy
    have hZ : ζ=(x:ℂ)+(Real.sqrt (s^2-x^2):ℂ)*I := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hx,hy]
    rw [hz',hZ]
  · right
    apply mem_singleton_iff.mpr
    rw [abs_of_neg (lt_of_not_ge hp)] at hy
    have hZ : ζ=(x:ℂ)-(Real.sqrt (s^2-x^2):ℂ)*I := by
      apply Complex.ext
      · simp [Complex.mul_re,hx]
      · simp [Complex.mul_im]
        linarith
    rw [hz',hZ]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_circle_excisions_finite_reference_contacts
