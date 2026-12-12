import Nuttall.DeficitIPhysicalY2CircleSourceEnvelope
import Nuttall.DeficitISzegoPhysicalTube

namespace Nuttall.DeficitI
open Complex Set Metric Filter MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot PhysicalCutClearance SzegoPhysicalTube
open scoped Topology
noncomputable section

/-- The full physical Airy circle avoids the two actual source endpoints
and remains in the strict Mellin tube. Thus the same literal coefficient
row has a local envelope, even at a regular source contact. -/
theorem physical_homogeneousY₂_local_envelope_on_actual_circle_of_local_continuity
    {n q : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b ρ dTube δ Kmax M : ℝ} {χ χ'' : ℝ → ℝ} (upper : Bool)
    (hρ : 0 < ρ) (hρb : ρ < b) (hM : 1 < M)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    {w₀ : ℂ} (hCircle : ‖w₀-cartPoint a (if upper then b else -b)‖=ρ) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    dTube=d →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d)) →
    ∃ J : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖physicalHomogeneousY c₀ a b χ q τ d w 1‖ ≤ J := by
  intro X eps d hd hg
  have hb := hρ.trans hρb
  let A := cartPoint a (if upper then b else -b)
  have hA : A ∈ curvedCut b χ := by
    change A.im ∈ Icc (-b) b ∧ A.re = χ A.im
    cases upper
    · change (cartPoint a (-b)).im ∈ Icc (-b) b ∧
        (cartPoint a (-b)).re = χ (cartPoint a (-b)).im
      rw [cartPoint_re,cartPoint_im]
      exact ⟨⟨le_rfl,by linarith⟩,hEnds.1.symm⟩
    · change (cartPoint a b).im ∈ Icc (-b) b ∧
        (cartPoint a b).re = χ (cartPoint a b).im
      rw [cartPoint_re,cartPoint_im]
      exact ⟨⟨by linarith,le_rfl⟩,hEnds.2.symm⟩
  have hc : ‖w₀-A‖=ρ := hCircle
  have hTube : w₀ ∈ physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist w₀ (curvedCut b χ) < M*ρ
    have H := infDist_le_dist_of_mem hA (x:=w₀)
    rw [dist_eq_norm,hc] at H
    exact H.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hM hρ)
  have hClear : 128 < d*w₀.re := by
    have H := (HT.tube_disk_pointwise w₀ hTube w₀ (mem_closedBall_self hρ.le)).1
    rw [← hd]
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using H
  have hUpper : w₀ ≠ cartPoint a b := by
    intro eq
    have H := Complex.abs_im_le_norm (w₀-A)
    rw [hc,Complex.sub_im,eq,cartPoint_im] at H
    cases upper
    · change |b-(cartPoint a (-b)).im| ≤ ρ at H
      rw [cartPoint_im,abs_of_nonneg (by linarith : 0 ≤ b-(-b))] at H
      linarith
    · change ‖w₀-cartPoint a b‖=ρ at hc
      rw [eq,sub_self,norm_zero] at hc
      linarith
  have hLower : w₀ ≠ cartPoint a (-b) := by
    intro eq
    have H := Complex.abs_im_le_norm (w₀-A)
    rw [hc,Complex.sub_im,eq,cartPoint_im] at H
    cases upper
    · change ‖w₀-cartPoint a (-b)‖=ρ at hc
      rw [eq,sub_self,norm_zero] at hc
      linarith
    · change |-b-(cartPoint a b).im| ≤ ρ at H
      rw [cartPoint_im,abs_of_nonpos (by linarith : -b-b ≤ 0)] at H
      linarith
  exact physical_homogeneousY₂_off_source_local_envelope_of_local_continuity hq c₀ τ hX hb  hχ hEnds
    hEven hDeriv hDerivCont hSecond hUpper hLower hClear hg

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem physical_homogeneousY₂_local_envelope_on_actual_circle
    {n q : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b ρ dTube δ Kmax M : ℝ} {χ χ'' : ℝ → ℝ} (upper : Bool)
    (hρ : 0 < ρ) (hρb : ρ < b) (hM : 1 < M)
    (hχm : Measurable χ) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    {w₀ : ℂ} (hCircle : ‖w₀-cartPoint a (if upper then b else -b)‖=ρ) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    dTube=d →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d)) →
    ∃ J : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖physicalHomogeneousY c₀ a b χ q τ d w 1‖ ≤ J := by
  exact @physical_homogeneousY₂_local_envelope_on_actual_circle_of_local_continuity
    n q hq c₀ τ hX a b ρ dTube δ Kmax
    M χ χ'' upper hρ hρb hM hχ hEnds hEven hDeriv hDerivCont
    hSecond HT w₀ hCircle

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_homogeneousY₂_local_envelope_on_actual_circle

#print axioms Nuttall.DeficitI.physical_homogeneousY₂_local_envelope_on_actual_circle_of_local_continuity
