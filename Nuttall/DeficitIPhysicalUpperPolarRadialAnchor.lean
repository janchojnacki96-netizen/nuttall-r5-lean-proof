import Nuttall.DeficitIPhysicalUpperPolarWedgeWest
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue

/-! A radial parameter is selected from the actual outgoing curve, not
from an independently chosen model ray. Positive radial derivative makes
this anchor unique. At equal radii, ordinary argument difference is
exactly the rotation used by the signed upper inverse-chart lemma. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set
open scoped Topology
noncomputable section

theorem upper_polar_rotate_at_equal_radius {l z : ℂ} (h : Complex.normSq l = Complex.normSq z) :
    l*Complex.exp (((z.arg-l.arg:ℝ):ℂ)*I) = z := by
  have hn : ‖l‖ = ‖z‖ := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
    have hprod : (‖l‖-‖z‖)*(‖l‖+‖z‖)=0 := by linear_combination h
    rcases mul_eq_zero.mp hprod with H | H
    · linarith
    · linarith [norm_nonneg l,norm_nonneg z]
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I l]
  rw [mul_assoc,← Complex.exp_add]
  rw [show (l.arg:ℂ)*I+(((z.arg-l.arg:ℝ):ℂ)*I) = (z.arg:ℂ)*I by push_cast; ring]
  rw [hn,Complex.norm_mul_exp_arg_mul_I]

theorem upper_vertical_radial_unique_anchor
    {g : ℝ → ℂ} {tL tR t₀ : ℝ}
    (h₀ : t₀ ∈ Ioo tL tR)
    (hC : ContinuousOn g (Icc tL tR))
    (hD : ∀ t ∈ Ioo tL tR, ∃ s > 0,
      HasDerivAt (fun v => Complex.normSq (g v)) s t) :
    ∀ᶠ z in 𝓝 (g t₀), ∃! t, t ∈ Ioo tL tR ∧
      Complex.normSq (g t) = Complex.normSq z := by
  let R : ℝ → ℝ := fun t => Complex.normSq (g t)
  have hRC : ContinuousOn R (Icc tL tR) := Complex.continuous_normSq.comp_continuousOn hC
  have hInc : StrictMonoOn R (Icc tL tR) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hRC
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨s,hs,hd⟩ := hD t ht
    exact hd.deriv.symm ▸ hs
  have hL : R tL < R t₀ := hInc ⟨le_rfl,(h₀.1.trans h₀.2).le⟩ (Ioo_subset_Icc_self h₀) h₀.1
  have hR : R t₀ < R tR := hInc (Ioo_subset_Icc_self h₀) ⟨(h₀.1.trans h₀.2).le,le_rfl⟩ h₀.2
  have hT : Tendsto Complex.normSq (𝓝 (g t₀)) (𝓝 (R t₀)) :=
    Complex.continuous_normSq.continuousAt
  have hNear := hT.eventually (Ioo_mem_nhds hL hR)
  filter_upwards [hNear] with z hz
  have H : Complex.normSq z ∈ Icc (R tL) (R tR) := ⟨hz.1.le,hz.2.le⟩
  obtain ⟨t,ht,hEq⟩ := intermediate_value_Icc (h₀.1.trans h₀.2).le hRC H
  have ht' : t ∈ Ioo tL tR := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · intro E
      rw [← E] at hEq
      rw [← hEq] at hz
      exact lt_irrefl _ hz.1
    · intro E
      rw [E] at hEq
      rw [← hEq] at hz
      exact lt_irrefl _ hz.2
  exact ⟨t,⟨ht',hEq⟩,fun u hu => hInc.injOn (Ioo_subset_Icc_self hu.1) ht (hu.2.trans hEq.symm)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.upper_polar_rotate_at_equal_radius
#print axioms Nuttall.DeficitI.upper_vertical_radial_unique_anchor
