import Nuttall.DeficitIIFirstModeEndpointInverseRawAnalytic

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound
noncomputable section
set_option autoImplicit false

/-- On the parallel part of the actual endpoint model, the logarithm domain
is controlled by transverse width, not by distance along the negative
model axis. This also applies at a boundary point with either raw label. -/
theorem firstMode_endpoint_negative_model_logDomain_of_transverse_width
    {Q : Scales} {A l : ℂ} {Lc F F₁ F₂ : ℂ → ℂ}
    {σ dlo dhi : ℝ} (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ σ)
    {a b d ρ M Xr L η B K : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t ∈ Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hl : l ∈ closedBall (0:ℂ) Q.S)
    (hRe : l.re ≤ 0) (hWidth : Q.V*|l.im| < M*ρ) :
    D.Z l ∈ firstModeLogDomain d := by
  let t := -l.re
  have ht0 : 0 ≤ t := neg_nonneg.mpr hRe
  have hln : ‖l‖ ≤ Q.S := by simpa only [mem_closedBall,dist_zero_right] using hl
  have htS : t ≤ Q.S := by
    change -l.re ≤ Q.S
    rw [← abs_of_nonpos hRe]
    exact (Complex.abs_re_le_norm l).trans hln
  have htBall : (-(t:ℂ)) ∈ closedBall (0:ℂ) Q.S := by
    simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0] using htS
  have hDist := C.distortion (-(t:ℂ)) htBall l hl
  have hDiff : l - (-(t:ℂ)) = (l.im:ℂ)*I := by
    apply Complex.ext <;> simp [t,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  have hNorm : ‖l - (-(t:ℂ))‖ = |l.im| := by
    rw [hDiff,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply HS.tube_subset
  change infDist (D.Z l) (curvedCut b χ) < M*ρ
  calc
    _ ≤ dist (D.Z l) (D.Z (-(t:ℂ))) := infDist_le_dist_of_mem (hAxis t ⟨ht0,htS⟩)
    _ = ‖D.Z l - D.Z (-(t:ℂ))‖ := dist_eq_norm _ _
    _ ≤ Q.V*‖l - (-(t:ℂ))‖ := hDist
    _ < M*ρ := hNorm.symm ▸ hWidth

end
end Nuttall.DeficitII
