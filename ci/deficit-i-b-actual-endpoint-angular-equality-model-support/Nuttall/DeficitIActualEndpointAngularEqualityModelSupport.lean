import Nuttall.DeficitICauchyEndpointAngularProfile
import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitIActualModelHorizontalAfterStopHeight

namespace Nuttall.DeficitI
open Complex Set Metric LensEndpointAngles LensPhysicalOrientation LensCommonCollar LensActualEndpointSupport
noncomputable section

private theorem actual_endpoint_angular_point
    {ρ c₁ C₁ : ℝ} (upper : Bool) {z : ℂ}
    (hArg : z.arg = if upper then lensTurnAngleAtSq ρ c₁ C₁ (‖z‖^2)
        else -lensTurnAngleAtSq ρ c₁ C₁ (‖z‖^2)) :
    z = lensPoint ‖z‖ upper (Real.pi-lensTurnAngleAtSq ρ c₁ C₁ (‖z‖^2)) := by
  let r := ‖z‖
  let θ := lensTurnAngleAtSq ρ c₁ C₁ (r^2)
  have hAngle : z.arg = lensAngle upper (Real.pi-θ) := by
    change z.arg = if upper then θ else -θ at hArg
    simpa only [lensAngle,sub_sub_cancel] using hArg
  change z = lensPoint r upper (Real.pi-θ)
  rw [lensPoint, ← hAngle, Complex.ofReal_cos, Complex.ofReal_sin]
  exact (Complex.norm_mul_cos_add_sin_mul_I z).symm

/-- Reconstruction of an exact angular equality point on the genuine
three-piece model support, with only the initial and terminal radial
truncations left to its physical chart. The transition is the exact
smooth profile, not a surrogate constant angle. -/
theorem actual_endpoint_angular_equality_mem_modelSupport
    {ρ c₁ C₁ start stop : ℝ} (hρ : 0 < ρ) (hc : 0 < c₁) (hSmall : 2*c₁ ≤ C₁)
    (upper : Bool) {z : ℂ}
    (hArg : z.arg = if upper then lensTurnAngleAtSq ρ c₁ C₁ (‖z‖^2)
        else -lensTurnAngleAtSq ρ c₁ C₁ (‖z‖^2))
    (hStart : ‖z‖ ≤ C₁*ρ → start ≤ ‖z‖)
    (hStop : 2*(C₁*ρ) ≤ ‖z‖ → ‖z‖ ≤ stop) :
    z ∈ modelSupport ρ c₁ C₁ start stop upper := by
  let r := ‖z‖
  let θ := lensTurnAngleAtSq ρ c₁ C₁ (r^2)
  have hC : 0 < C₁ := by linarith only [hc,hSmall]
  have hd : 0 < C₁*ρ := mul_pos hC hρ
  have hPolar : z = lensPoint r upper (Real.pi-θ) := actual_endpoint_angular_point upper hArg
  by_cases hL : r ≤ C₁*ρ
  · have ht : θ = 2*Real.pi/3 := lensTurnAngleAtSq_collar_core hd (norm_nonneg z) hL
    have he : Real.pi-θ = Real.pi/3 := by linarith only [ht]
    have hRay : lensRay upper r = lensPoint r upper (Real.pi/3) := by
      simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
    have hp : lensRay upper r = z := by rw [hRay, ← he]; exact hPolar.symm
    exact Or.inl (Or.inl ⟨r,⟨hStart hL,hL⟩,hp⟩)
  · by_cases hR : 2*(C₁*ρ) ≤ r
    · have hh := lensTurnAngleAtSq_horizontal_polar_point hρ hc hSmall hR upper
      change lensPoint r upper (Real.pi-θ) = lensHorizontal (c₁*ρ) upper r at hh
      exact Or.inr ⟨r,⟨hR,hStop hR⟩,hh.symm.trans hPolar.symm⟩
    · have hh : Real.pi-θ = lensAlpha ρ c₁ C₁ r := by
        have hr₀ : 0 ≤ r := norm_nonneg z
        simp only [θ,lensTurnAngleAtSq,Real.sqrt_sq hr₀,sub_sub_cancel]
      have ht : lensTransition ρ c₁ C₁ upper r = z := by
        change lensPoint r upper (lensAlpha ρ c₁ C₁ r) = z
        rw [← hh]
        exact hPolar.symm
      exact Or.inl (Or.inr ⟨r,⟨le_of_not_ge hL,le_of_not_ge hR⟩,ht⟩)

/-- The full admissible equality set on the true physical tip side,
outside its Airy disk, lies on the same stopped model image. The
first radius is the actual exit; the last radius is checked against
the actual signed physical stop height, not against an added radius. -/
theorem actual_endpoint_angular_equality_mem_physical_stopped_support
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (D : Chart Q A F F₁ F₂ Z Z₁ σ)
    {ρ start stop : ℝ} (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (upper : Bool) {w : ℂ} (hw : w ∈ closedBall A Q.R)
    (hChart : F w ∈ closedBall (0 : ℂ) Q.S)
    (hArg : (F w).arg = if upper then lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (‖F w‖^2)
        else -lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (‖F w‖^2))
    (hDisk : ρ ≤ ‖w-A‖) (hStart0 : 0 ≤ start) (hStart₁ : start ≤ Q.C₁*ρ)
    (hRad : StrictMonoOn (fun r => ‖Z (lensRay upper r)-A‖) (Icc 0 (Q.C₁*ρ)))
    (hExit : ‖Z (lensRay upper start)-A‖ = ρ)
    (hStop : 2*(Q.C₁*ρ) ≤ stop)
    (hEnd : lensHorizontal (Q.c₁*ρ) upper stop ∈ closedBall (0 : ℂ) Q.S)
    (hSide : σ*(Z (lensHorizontal (Q.c₁*ρ) upper stop)).im ≤ σ*w.im) :
    w ∈ Z '' modelSupport ρ Q.c₁ Q.C₁ start stop upper := by
  let r := ‖F w‖
  let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (r^2)
  have hW : Z (F w) = w := D.left w hw hChart
  have hP : F w = lensPoint r upper (Real.pi-θ) := actual_endpoint_angular_point upper hArg
  have hM : 0 < Q.c₁*ρ := mul_pos Q.c₁_pos hρ
  have hC : 0 < Q.C₁ := by linarith only [Q.c₁_pos,hSmall]
  have hd : 0 < Q.C₁*ρ := mul_pos hC hρ
  have hCmp : Q.c₁*ρ < 2*(Q.C₁*ρ) := by
    have H := mul_le_mul_of_nonneg_right hSmall hρ.le
    linarith only [H,hM,hd]
  refine ⟨F w, actual_endpoint_angular_equality_mem_modelSupport hρ Q.c₁_pos hSmall upper hArg ?_ ?_, hW⟩
  · intro hL
    have ht : θ = 2*Real.pi/3 := lensTurnAngleAtSq_collar_core hd (norm_nonneg _) hL
    have hA : Real.pi-θ = Real.pi/3 := by linarith only [ht]
    have hRay : lensRay upper r = lensPoint r upper (Real.pi/3) := by
      simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
    have hEq : lensRay upper r = F w := by rw [hRay, ← hA]; exact hP.symm
    by_contra! hLt
    have hlt := hRad ⟨norm_nonneg _,hL⟩ ⟨hStart0,hStart₁⟩ hLt
    change ‖Z (lensRay upper r)-A‖ < ‖Z (lensRay upper start)-A‖ at hlt
    rw [hEq,hW,hExit] at hlt
    exact (not_lt_of_ge hDisk) hlt
  · intro hR
    have hPol := lensTurnAngleAtSq_horizontal_polar_point hρ Q.c₁_pos hSmall hR upper
    change lensPoint r upper (Real.pi-θ) = lensHorizontal (Q.c₁*ρ) upper r at hPol
    have hEq : F w = lensHorizontal (Q.c₁*ρ) upper r := hP.trans hPol
    have hIm : (F w).im = (lensHorizontal (Q.c₁*ρ) upper stop).im := by
      rw [hEq,lensHorizontal_im,lensHorizontal_im]
    have hSide' : σ*(Z (lensHorizontal (Q.c₁*ρ) upper stop)).im ≤ σ*(Z (F w)).im := by
      rwa [hW]
    have hLeft := D.model_horizontal_after_stop_not_on_tip_side hChart hEnd hIm hSide'
    rw [hEq] at hLeft
    by_contra! hStrict
    have hAnti := lensHorizontal_strictAntiOn (Q.c₁*ρ) upper hM.le
    exact (not_lt_of_ge hLeft)
      (hAnti (hCmp.trans_le hStop) (hCmp.trans_le hR) hStrict)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_endpoint_angular_equality_mem_modelSupport

#print axioms Nuttall.DeficitI.actual_endpoint_angular_equality_mem_physical_stopped_support
