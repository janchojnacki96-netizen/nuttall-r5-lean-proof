import Nuttall.DeficitIPhysicalY2RegularCutTailAnalytic
import Nuttall.DeficitIPhysicalY2RegularCutSplit

namespace Nuttall.DeficitI
open Complex Set MeasureTheory TruncatedDeformation
open scoped Interval
noncomputable section

/-- The entire actual Y₂ row (finite K patch plus exact complement)
has ordinary analytic extensions to both sides, with signed
difference +F. The upward graph's physical left side is west. -/
theorem physicalY2_regular_cut_full_bank_extensions
    {a b c η δ : ℝ} {χ χ' χ'' : ℝ → ℝ} {P : Polynomial ℂ} {ω : ℂ → ℂ}
    {U V : Set ℂ} (hη : 0 < η) (hδ : 0 < δ)
    (hLower : -b < c-η) (hUpper : c+η < b)
    (hχGlobal : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hχ : ∀ y ∈ Icc (c-η) (c+η), HasDerivAt χ (χ' y) y)
    (hχ' : ContinuousOn χ' (Icc (c-η) (c+η)))
    (hχ'' : ∀ y ∈ Ioo (c-η) (c+η), HasDerivAt χ' (χ'' y) y)
    (hU : IsOpen U) (hVU : V ⊆ U)
    (hBand : V ⊆ {w : ℂ | |w.im-c| < η/2 ∧ w.re < χ w.im + δ})
    (hF : AnalyticOnNhd ℂ (fun z => P.eval z * ω z) U)
    (hFace : {z : ℂ | z.im ∈ Icc (c-η) (c+η) ∧
      z.re ∈ Icc (χ z.im) (χ z.im+δ)} ⊆ U)
    (hg : Integrable (physicalMomentDensity a b χ χ' P ω)) :
    let L := c-η
    let R := c+η
    let Q := fun y => χ y+δ
    let F := fun z : ℂ => P.eval z * ω z
    let K := fun (w z : ℂ) => F z/(z-w)
    let k : ℂ := (2*(Real.pi:ℂ)*I)⁻¹
    let T := fun w : ℂ => k*(graphHorizontal (K w) L (χ L) (Q L) -
      graphHorizontal (K w) R (χ R) (Q R) + graphUpward (K w) L R Q χ')
    let C := fun w : ℂ => k*(∫ y in (Ioc L R)ᶜ,
      physicalMomentDensity a b χ χ' P ω y/(physicalMomentPoint a b χ y-w))
    let Y := fun w : ℂ => k*(∫ y,
      physicalMomentDensity a b χ χ' P ω y/(physicalMomentPoint a b χ y-w))
    AnalyticOnNhd ℂ T V →
    AnalyticOnNhd ℂ (fun w => T w+C w) V ∧
    AnalyticOnNhd ℂ (fun w => (T w-F w)+C w) V ∧
    (∀ w ∈ V, w.re < χ w.im → w ∉ range (physicalMomentPoint a b χ) →
      Y w = T w+C w) ∧
    (∀ w ∈ V, χ w.im < w.re → w ∉ range (physicalMomentPoint a b χ) →
      Y w = (T w-F w)+C w) := by
  intro L R Q F K k T C Y hT
  have hab : c-η ≤ c+η := by linarith
  have hDQ : ∀ y ∈ Icc (c-η) (c+η), HasDerivAt Q (χ' y) y :=
    fun y hy => (hχ y hy).add_const δ
  have B := graphStrip_regular_bank_extensions hab hχ hDQ hχ' hχ' hχ'' hχ''
    (fun y _ => lt_add_of_pos_right (χ y) hδ) hU hF hFace hVU hT
  have hC : AnalyticOnNhd ℂ C V :=
    (physicalY2_regular_cut_tail_analytic hχGlobal hEnds hη hg).mono (fun w hw => (hBand hw).1)
  have hE : AnalyticOnNhd ℂ (fun w => T w-F w) V := B.2.1
  refine ⟨hT.add hC,hE.add hC,?_,?_⟩
  · intro w hw hWest hoff
    have hRow := physicalY2_integrable_off_contour (by linarith : 0 < b) hχGlobal hEnds hg hoff
    have hSplit : Y w = k*graphUpward (K w) L R χ χ'+C w :=
      physicalY2_regular_cut_split hη hLower hUpper hRow
    have hEq : k*graphUpward (K w) L R χ χ'=T w := B.2.2.1 w hw hWest
    rw [hSplit,hEq]
  · intro w hw hEast hoff
    have hRow := physicalY2_integrable_off_contour (by linarith : 0 < b) hχGlobal hEnds hg hoff
    have hSplit : Y w = k*graphUpward (K w) L R χ χ'+C w :=
      physicalY2_regular_cut_split hη hLower hUpper hRow
    have hw' := hBand hw
    have hL : c-η < w.im := by linarith [(abs_lt.mp hw'.1).1]
    have hR : w.im < c+η := by linarith [(abs_lt.mp hw'.1).2]
    have hEq : k*graphUpward (K w) L R χ χ'=T w-F w :=
      B.2.2.2 w hw hL hR hEast hw'.2
    rw [hSplit,hEq]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_regular_cut_full_bank_extensions
