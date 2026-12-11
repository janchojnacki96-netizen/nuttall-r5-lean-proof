import Nuttall.DeficitIPhysicalChartQuantitativeInverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv

/-! Angular derivative in the actual inverse coordinates. The angle
increases toward the auxiliary positive ray at the upper physical
vertical; negativity of this derivative is the west/plus test. -/
namespace Nuttall.DeficitI

open Complex Filter Set Metric
open scoped Topology
noncomputable section

theorem physicalTip_inverse_angular_deriv
    {A : ℂ} {L : ℂ → ℂ} {r s dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    {l : ℂ} (hl : l ∈ closedBall (0:ℂ) s) :
    HasDerivAt (fun θ : ℝ => (D.Z (l*Complex.exp ((θ:ℂ)*I))).re)
      (-(D.Z₁ l*l).im) (0:ℝ) := by
  let g : ℝ → ℂ := fun θ => l*Complex.exp ((θ:ℂ)*I)
  have hθ : HasDerivAt (fun θ : ℝ => (θ:ℂ)*I) I (0:ℝ) := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const I
  have hE := (Complex.hasDerivAt_exp (((0:ℝ):ℂ)*I)).scomp (0:ℝ) hθ
  have hg : HasDerivAt g (l*I) (0:ℝ) := by
    simpa only [g,Function.comp_def,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
      smul_eq_mul,mul_one] using hE.const_mul l
  have h0 : g 0 = l := by simp [g]
  have hdAt : HasDerivAt D.Z (D.Z₁ l) (g 0) := by
    rw [h0]
    exact (D.first l hl).1
  have hd : HasDerivAt (D.Z ∘ g) ((l*I)*D.Z₁ l) (0:ℝ) := by
    simpa only [smul_eq_mul] using hdAt.scomp (0:ℝ) hg
  have hp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have he : (((l*I)*D.Z₁ l)).re = -(D.Z₁ l*l).im := by
    rw [show (l*I)*D.Z₁ l = (D.Z₁ l*l)*I by ring,Complex.mul_re]
    simp
  simpa only [Function.comp_def,Complex.reCLM_apply,he,g] using hp

/-- At a true vertical point, an outward angular increment goes to the
west, while a negative angular increment goes east. These are bounded
open trace neighborhoods, not a global wedge construction. -/
theorem physicalTip_inverse_angular_sides
    {A : ℂ} {L : ℂ → ℂ} {r s dlo dhi K a : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    {l : ℂ} (hl : l ∈ closedBall (0:ℂ) s)
    (hVert : (D.Z l).re = a) (hGrow : 0 < (D.Z₁ l*l).im) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ θ : ℝ, θ ∈ Ioo 0 δ → (D.Z (l*Complex.exp ((θ:ℂ)*I))).re < a) ∧
      (∀ θ : ℝ, θ ∈ Ioo (-δ) 0 → a < (D.Z (l*Complex.exp ((θ:ℂ)*I))).re) := by
  let F : ℝ → ℝ := fun θ => (D.Z (l*Complex.exp ((θ:ℂ)*I))).re
  have hF : HasDerivAt F (-(D.Z₁ l*l).im) 0 := physicalTip_inverse_angular_deriv D hl
  have hF0 : F 0 = a := by simpa [F] using hVert
  have hR : ∀ᶠ θ in 𝓝[>] (0:ℝ), θ⁻¹*(F θ-F 0)<0 := by
    simpa only [zero_add,smul_eq_mul] using
      hF.tendsto_slope_zero_right.eventually (Iio_mem_nhds (neg_lt_zero.mpr hGrow))
  have hL : ∀ᶠ θ in 𝓝[<] (0:ℝ), θ⁻¹*(F θ-F 0)<0 := by
    simpa only [zero_add,smul_eq_mul] using
      hF.tendsto_slope_zero_left.eventually (Iio_mem_nhds (neg_lt_zero.mpr hGrow))
  have hR' : ∀ᶠ θ in 𝓝 (0:ℝ), θ∈Ioi 0 → θ⁻¹*(F θ-F 0)<0 :=
    eventually_inf_principal.mp hR
  have hL' : ∀ᶠ θ in 𝓝 (0:ℝ), θ∈Iio 0 → θ⁻¹*(F θ-F 0)<0 :=
    eventually_inf_principal.mp hL
  obtain ⟨δr,hδr,hNearR⟩ := Metric.eventually_nhds_iff_ball.mp hR'
  obtain ⟨δl,hδl,hNearL⟩ := Metric.eventually_nhds_iff_ball.mp hL'
  let δ := min δr δl
  refine ⟨δ,lt_min hδr hδl,?_,?_⟩
  · intro θ hθ
    have hB : θ ∈ ball (0:ℝ) δr := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hθ.1]
      exact hθ.2.trans_le (min_le_left _ _)
    have hneg := hNearR θ hB hθ.1
    have hsub : F θ-F 0 < 0 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr hθ.1).le hn)) hneg
    change F θ < a
    linarith
  · intro θ hθ
    have hB : θ ∈ ball (0:ℝ) δl := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_neg hθ.2]
      exact (by linarith [hθ.1] : -θ < δ).trans_le (min_le_right _ _)
    have hneg := hNearL θ hB hθ.2
    have hθ0 : θ < 0 := hθ.2
    have hθinvneg : θ⁻¹ < 0 := by
      rw [← one_div]
      exact div_neg_of_pos_of_neg (by norm_num : (0:ℝ)<1) hθ0
    have hsub : 0 < F θ-F 0 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hθinvneg.le hn)) hneg
    change a < F θ
    linarith

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalTip_inverse_angular_deriv
#print axioms Nuttall.DeficitI.physicalTip_inverse_angular_sides
