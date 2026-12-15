import Nuttall.DeficitIIFirstModeAmbientRowProduct
import Nuttall.DeficitIIFirstModeRegularLensRowCap
import Nuttall.DeficitIIFirstModeSourceCapOffTips
import Nuttall.DeficitIIFirstModeRegularDiskActualInverseCaps

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation HomogeneousRow
open LowerEndpointGraph CurvedRoot CurvedQuarterRoot LensCommonCollar PhysicalCutClearance
open SzegoLocalTubeBound SzegoPhysicalTube Airy Airy.Saddle OuterReflection
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate
noncomputable section

/-- On either physical endpoint disk, the actual stopped first-mode
row is locally bounded at every non-tip point satisfying the literal
tube, opposite-disk and graph guards. This is a fixed-rank bound. -/
theorem firstMode_stopped_H_ambient_at_regular_physical_disk
    (stop : D10ActualStoppedContour)
    {q p : ℕ} (hq : 0 < q) (Q : Scales)
    {a b d ρ s M Xr L η B G u h R lam ε : ℝ} {χ χ₂ : ℝ → ℝ} {w₀ ell : ℂ} {W : Set ℂ}
    {F₁ F₂ Z Z₁ : ℂ → ℂ}
    (DC : Chart Q (cartPoint a b) (stop.F true) F₁ F₂ Z Z₁ 1)
    (c : Fin p → ℂ) (lower : Bool) (j : Fin 2)
    (hs : 0 < s) (hsρ : s ≤ ρ) (hρb : ρ < b) (hM : 1 < M)
    (hρR : ρ ≤ Q.R) (hρS : Q.U*ρ ≤ Q.S)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hCircle : ‖w₀-cartPoint a (if !lower then b else -b)‖=s)
    (hRef : ‖(if lower then conj w₀ else w₀)-cartPoint a b‖=s)
    (hu : 0 < u) (hd : 0 < d) (hIm : w₀.im ≠ 0)
    (hA : w₀ ≠ cartPoint a b) (hB : w₀ ≠ cartPoint a (-b))
    (hClear : 128 < d*w₀.re) (hLog : w₀ ∈ firstModeLogDomain d)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ t ∈ Ioo (-b) b, a < χ t)
    (hDX : ∀ t ∈ Ioo (-b) b, HasDerivAt χ (deriv χ t) t)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ t ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ t) t)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hOther : (stop.E (!(!lower))).ρ < ‖w₀-(stop.E (!(!lower))).chart.tip‖) :
    ∃ B₀ ≥ 0, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖(firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell w).ofLp j‖ ≤ B₀ := by
  have hb : 0 < b := (hs.trans_le hsρ).trans hρb
  have hY := firstModeY₂_local_cap_off_tips (q:=q) (ε:=ε) c hb hd hχ hEnds hRight hDX hDC hD₂ hI hA hB (show w₀ ∈ slitPlane from hLog.1)
  have hS := firstMode_lensRow_local_cap_of_source (u:=u) (h:=h) (R:=R) (lam:=lam) q p c ell w₀ hu hb hd hIm hA hB hClear hLog hY
  have hP := firstMode_regular_disk_actual_inverse_caps (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
    hq Q DC lower hs hsρ hρb hM hρR hρS HS hEven hCircle hRef hu hd hIm hA hB hClear
  apply firstMode_stopped_H_ambient_circle_of_row_and_inverse_caps
    stop q p a b u h R lam d ε ρ χ c ell (!lower) w₀ j hOther
  · exact hS
  · cases lower <;> simpa using hP

end
end Nuttall.DeficitII
