import Nuttall.DeficitIPhysicalY2ActualCircleEnvelope
import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitICauchyCircleRayGeometry

namespace Nuttall.DeficitI
open Complex Set Metric Filter MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot PhysicalCutClearance
open scoped Topology BigOperators
noncomputable section

/-- Single fixed-q bound for the same canonical Mellin Y₂ on the literal
D8 circle after dropping exactly its original-source contacts. No angles
are changed and no bound at contact values is needed. -/
theorem actual_mellinY₂_bounded_on_D8_circle_off_source_of_local_continuity
    {n p : ℕ} (hn : 0 < n) (c : Fin p → ℂ) (t : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    {a b ρ dTube δ Kmax M : ℝ} {χ χ'' : ℝ → ℝ} (lower : Bool)
    (hρ : 0 < ρ) (hρb : ρ < b) (hM : 1 < M)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hRight : ∀ y ∈ Ioo (-b) b, a ≤ χ y)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ)) :
    let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hX)⁻¹
    let d := 4*(n:ℝ)*ε
    let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
    dTube=d → 128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight n d ε)) →
    ∃ B₂ : ℝ, ∀ θ : ℝ, γ θ ∉ range (physicalMomentPoint a b χ) →
      ‖physicalMellinY₂ n p a b d ε χ c (γ θ)‖ ≤ B₂ := by
  classical
  intro ε d γ hd ha hg
  have hDen := actualMellin_rawDensity_eq_physicalDensity hn t hX c hRight ha
  have hg' : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight n t d)) := by rwa [hDen]
  let A := cartPoint a (if !lower then b else -b)
  let K := Metric.sphere A ρ
  let source := range (physicalMomentPoint a b χ)
  let Y := fun w => ‖physicalHomogeneousY c a b χ n t d w 1‖
  have hK : IsCompact K := isCompact_sphere _ _
  have hLocal (w : ℂ) (hw : w ∈ K) :
      ∃ J : ℝ, {v : ℂ | v ∉ source → Y v ≤ J} ∈ 𝓝 w := by
    have hCircle : ‖w-cartPoint a (if !lower then b else -b)‖=ρ := by
      simpa only [K,A,mem_sphere,dist_eq_norm] using hw
    exact physical_homogeneousY₂_local_envelope_on_actual_circle_of_local_continuity hn c t hX (!lower)
      hρ hρb hM  hχ hEnds hEven hDeriv hDerivCont hSecond HT hCircle hd hg'
  choose J hJ using hLocal
  let U (w : ℂ) (hw : w ∈ K) : Set ℂ := {v | v ∉ source → Y v ≤ J w hw}
  obtain ⟨I,hCover⟩ := hK.elim_nhds_subcover' U hJ
  let cap (w : K) : ℝ := |J w w.property|
  refine ⟨∑ w ∈ I, cap w,?_⟩
  intro θ hoff
  have hCenter (s : ℝ) : cauchyD8CircleCenter a s = cartPoint a s := by
    apply Complex.ext
    · rw [cartPoint_re]; rfl
    · rw [cartPoint_im]; rfl
  have hγ : γ θ ∈ K := by
    rw [show K = Metric.sphere A ρ from rfl,mem_sphere,dist_eq_norm]
    cases lower
    · change ‖cauchyD8UpperCircle a b ρ θ-cartPoint a b‖=ρ
      rw [← hCenter]
      exact cauchyCirclePoint_norm_sub_center Complex.norm_I hρ.le _ _
    · change ‖cauchyD8LowerCircle a b ρ θ-cartPoint a (-b)‖=ρ
      rw [← hCenter]
      exact cauchyCirclePoint_norm_sub_center (by simp : ‖-Complex.I‖=1) hρ.le _ _
  obtain ⟨x,hx,hγU⟩ := Set.mem_iUnion₂.mp (hCover hγ)
  have hBound : Y (γ θ) ≤ J x x.property := hγU hoff
  have hNonneg (j : K) : 0 ≤ cap j := abs_nonneg _
  have hSum : cap x ≤ ∑ w ∈ I, cap w :=
    Finset.single_le_sum (fun (j : K) _ => hNonneg j) hx
  rw [← actualMellin_rawY₂_eq_physicalY₂ hn t hX c hRight ha]
  exact hBound.trans ((le_abs_self _).trans hSum)

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem actual_mellinY₂_bounded_on_D8_circle_off_source
    {n p : ℕ} (hn : 0 < n) (c : Fin p → ℂ) (t : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    {a b ρ dTube δ Kmax M : ℝ} {χ χ'' : ℝ → ℝ} (lower : Bool)
    (hρ : 0 < ρ) (hρb : ρ < b) (hM : 1 < M)
    (hχm : Measurable χ) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hRight : ∀ y ∈ Ioo (-b) b, a ≤ χ y)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ)) :
    let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hX)⁻¹
    let d := 4*(n:ℝ)*ε
    let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
    dTube=d → 128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight n d ε)) →
    ∃ B₂ : ℝ, ∀ θ : ℝ, γ θ ∉ range (physicalMomentPoint a b χ) →
      ‖physicalMellinY₂ n p a b d ε χ c (γ θ)‖ ≤ B₂ := by
  exact @actual_mellinY₂_bounded_on_D8_circle_off_source_of_local_continuity
    n p hn c t hX a b ρ dTube δ Kmax
    M χ χ'' lower hρ hρb hM hχ hEnds hEven hRight hDeriv
    hDerivCont hSecond HT

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellinY₂_bounded_on_D8_circle_off_source

#print axioms Nuttall.DeficitI.actual_mellinY₂_bounded_on_D8_circle_off_source_of_local_continuity
