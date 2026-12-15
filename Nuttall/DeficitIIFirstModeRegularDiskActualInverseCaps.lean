import Nuttall.DeficitIIFirstModeRegularDiskScalarCaps
import Nuttall.DeficitIIFirstModeRegularDiskInverseCaps

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set Metric Filter TruncatedDeformation CurvedRoot CurvedQuarterRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open Airy Airy.Saddle OuterReflection SzegoPhysicalTube SzegoInfinity OuterModel
open OuterLog SzegoRegularizedTrace OuterPhysicalPrefactor
open scoped ComplexConjugate Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- The selected first-mode inverse bounds use the actual curved
phase and both reflected root choices, with no free phase or root cap. -/
theorem firstMode_regular_disk_actual_inverse_caps
    {q : ℕ} (hq : 0 < q) (Q : Scales)
    {a b d ρ s M Xr L η B G u h R lam ε : ℝ} {χ : ℝ → ℝ} {w₀ : ℂ} {W : Set ℂ}
    {chart F₁ F₂ Z Z₁ : ℂ → ℂ}
    (DC : Chart Q (cartPoint a b) chart F₁ F₂ Z Z₁ 1)
    (lower : Bool)
    (hs : 0 < s) (hsρ : s ≤ ρ) (hρb : ρ < b) (hM : 1 < M)
    (hρR : ρ ≤ Q.R) (hρS : Q.U*ρ ≤ Q.S)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hCircle : ‖w₀-cartPoint a (if !lower then b else -b)‖=s)
    (hRef : ‖(if lower then conj w₀ else w₀)-cartPoint a b‖=s)
    (hu : 0 < u) (hd : 0 < d) (hIm : w₀.im ≠ 0)
    (hA : w₀ ≠ cartPoint a b) (hB : w₀ ≠ cartPoint a (-b)) (hClear : 128 < d*w₀.re) :
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let Pu := firstModeUpperCircleValue q ρ a b d χ chart φ
    let P := fun w => if lower then lowerParametrixReflection Pu w else Pu w
    ∃ Bp Bn : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖(P w)⁻¹‖ ≤ Bp ∧ ‖firstModeOuterModelInv a b d χ w‖ ≤ Bn := by
  intro φ Pu P
  have hb : 0 < b := (hs.trans_le hsρ).trans hρb
  obtain ⟨Am,Ap,R₀,Φ,hCaps⟩ :=
    firstMode_regular_disk_scalar_caps (h:=h) (R:=R) (lam:=lam) (ε:=ε) (χ:=χ)
      q 0 w₀ hu hb hd hIm hA hB hClear
  apply firstMode_regular_disk_inverse_caps (R₀:=R₀) (Φ:=Φ)
    hq Q DC lower hs hsρ hρb hM hρR hρS HS hEven hCircle hRef
  filter_upwards [hCaps] with w hw
  intro _
  let wp := if lower then conj w else w
  refine ⟨(hw lower).2.2.2,?_⟩
  intro v hv
  rcases hv with hv|hv
  · have hh : v = w := mem_singleton_iff.mp hv
    subst v
    exact (hw false).2.2.1
  · have hh : v = wp := mem_singleton_iff.mp hv
    subst v
    exact (hw lower).2.2.1

end
end Nuttall.DeficitII
