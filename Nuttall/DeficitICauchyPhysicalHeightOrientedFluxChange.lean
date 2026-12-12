import Nuttall.DeficitICauchyPhysicalHeightGraphStrictJets
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Nuttall.DeficitI
open Set Complex MeasureTheory
open scoped Interval
noncomputable section

/-- Exact oriented change to the HEIGHT parameter on one strict
clipped piece of the actual physical curve. The endpoints remain
in native traversal order, so decreasing-height pieces reverse
the graph integral automatically; there is no absolute-value
replacement in the Cauchy flux. -/
theorem physical_height_graph_oriented_flux_change
    {a b : ℝ} {γ γ₁ : ℝ→ℂ} {x x₁ : ℝ→ℝ} {F : ℂ→ℂ}
    (hγ : ∀ t∈uIcc a b, HasDerivAt γ (γ₁ t) t)
    (hV : ContinuousOn (fun t => (γ₁ t).im) (uIcc a b))
    (hNonzero : ∀ t∈uIcc a b, (γ₁ t).im≠0)
    (hPoint : ∀ t∈uIcc a b,
      γ t = (x (γ t).im:ℂ)+((γ t).im:ℂ)*I)
    (hSlope : ∀ t∈uIcc a b,
      x₁ (γ t).im=(γ₁ t).re/(γ₁ t).im)
    (hIntegrand : ContinuousOn
      (fun y : ℝ => ((x₁ y:ℂ)+I)*F ((x y:ℂ)+(y:ℂ)*I))
      ((fun t => (γ t).im) '' uIcc a b)) :
    (∫ t in a..b, γ₁ t*F (γ t)) =
      ∫ y in (γ a).im..(γ b).im, ((x₁ y:ℂ)+I)*F ((x y:ℂ)+(y:ℂ)*I) := by
  let h := fun t => (γ t).im
  let v := fun t => (γ₁ t).im
  let G := fun y : ℝ => ((x₁ y:ℂ)+I)*F ((x y:ℂ)+(y:ℂ)*I)
  have hh (t : ℝ) (ht : t∈uIcc a b) : HasDerivAt h (v t) t := by
    simpa only [h,v,Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ t ht)
  have he (t : ℝ) (ht : t∈uIcc a b) :
      γ₁ t*F (γ t)=v t • (G ∘ h) t := by
    have hVel : (v t:ℂ)*((x₁ (h t):ℂ)+I)=γ₁ t := by
      change ((γ₁ t).im:ℂ)*((x₁ (γ t).im:ℂ)+I)=γ₁ t
      rw [hSlope t ht]
      apply Complex.ext
      · simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,
          Complex.ofReal_im,Complex.I_re,Complex.I_im,add_zero,zero_mul,sub_zero]
        field_simp [hNonzero t ht]
      · simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,
          Complex.ofReal_im,Complex.I_im,zero_add,mul_one,zero_mul,add_zero]
    change γ₁ t*F (γ t)=v t • (((x₁ (h t):ℂ)+I)*F ((x (h t):ℂ)+(h t:ℂ)*I))
    rw [Complex.real_smul,← mul_assoc,hVel]
    have hp : (x (h t):ℂ)+(h t:ℂ)*I=γ t := (hPoint t ht).symm
    rw [hp]
  rw [intervalIntegral.integral_congr he]
  exact intervalIntegral.integral_deriv_smul_comp' hh hV hIntegrand

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_height_graph_oriented_flux_change
