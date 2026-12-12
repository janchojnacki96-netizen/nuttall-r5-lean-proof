import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitIActualInternalAiryCriticalEndpointHeights

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar
open scoped ComplexConjugate

/-- At a nonstationary height on either actual model-axis arc, the
corresponding forward chart transverse coordinate has nonzero
real-horizontal derivative. The inverse and forward jets are for
the very same endpoint certificate. -/
theorem actual_internalAiry_chart_horizontal_transverse
    {Q : LensCommonCollar.Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart Q A F F₁ F₂ Z Z₁ σ)
    (j : Bool ⊕ Bool) {t : ℝ}
    (hp : (t:ℂ)*actualInternalAiryDirection j ∈ closedBall (0:ℂ) Q.S)
    (hv : (Z₁ ((t:ℂ)*actualInternalAiryDirection j) * actualInternalAiryDirection j).im ≠ 0) :
    let e := actualInternalAiryDirection j
    let p := (t:ℂ)*e
    let w := Z p
    (conj e * F₁ w).im ≠ 0 := by
  intro e p w h0
  let v := Z₁ p * e
  let k := conj e * F₁ w
  have hz : Z₁ p ≠ 0 := by
    intro h
    apply hv
    change v.im = 0
    simp [v,h]
  have hf : F₁ w ≠ 0 := by
    intro h
    exact hz (by rw [(D.inverse p hp).2]; change (F₁ w)⁻¹ = 0; rw [h,inv_zero])
  have hFZ : F₁ w * Z₁ p = 1 := by
    rw [(D.inverse p hp).2]
    exact mul_inv_cancel₀ hf
  have hk : k ≠ 0 := by
    have he : e ≠ 0 := by
      intro he
      apply hv
      change v.im = 0
      simp [v,he]
    exact mul_ne_zero (fun h => he (by simpa using congrArg conj h)) hf
  have hkr : k.re ≠ 0 := by
    intro h
    exact hk (Complex.ext (by simpa using h) (by change k.im = 0; exact h0))
  have hkvi : (k*v).im = 0 := by
    have hEq : k * v = conj e * e := by
      dsimp only [k,v]
      calc
        conj e * F₁ w * (Z₁ p * e) = conj e * (F₁ w * Z₁ p) * e := by ring
        _ = conj e * e := by rw [hFZ,mul_one]
    rw [hEq]
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  have hki : k.im = 0 := h0
  rw [Complex.mul_im,hki,zero_mul,add_zero] at hkvi
  exact (mul_ne_zero hkr hv) hkvi

end Nuttall.DeficitI
