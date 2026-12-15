import Nuttall.DeficitIIFirstModeAiryValueCaps
import Nuttall.DeficitIIFirstModeSelectedAiryInverseBound
import Nuttall.DeficitIActualRegularCircleAmbientTubeGuards
import Nuttall.DeficitIActualRegularCircleAmbientAiryCaps

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set Metric Filter TruncatedDeformation CurvedRoot CurvedQuarterRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open Airy Airy.Saddle OuterReflection SzegoPhysicalTube SzegoInfinity OuterModel
open OuterLog SzegoRegularizedTrace OuterPhysicalPrefactor
open scoped ComplexConjugate Topology Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 2600000 in
/-- Fixed-order ambient inverse bounds at any non-tip point of the
closed signed endpoint disks. Geometry supplies the same reflected
chart, tube membership, and both tip distances. Only the local phase
and root size inputs are left explicit. -/
theorem firstMode_regular_disk_inverse_caps
    {q : ℕ} (hq : 0 < q) (Q : Scales)
    {a b d ρ s M Xr L η B G R₀ Φ : ℝ} {χ : ℝ → ℝ} {w₀ : ℂ} {W : Set ℂ}
    {chart F₁ F₂ Z Z₁ φ : ℂ → ℂ}
    (DC : Chart Q (cartPoint a b) chart F₁ F₂ Z Z₁ 1)
    (lower : Bool)
    (hs : 0 < s) (hsρ : s ≤ ρ) (hρb : ρ < b) (hM : 1 < M)
    (hρR : ρ ≤ Q.R) (hρS : Q.U*ρ ≤ Q.S)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hCircle : ‖w₀-cartPoint a (if !lower then b else -b)‖=s)
    (hRef : ‖(if lower then conj w₀ else w₀)-cartPoint a b‖=s)
    (hCost : ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      let wp := if lower then conj w else w
      ‖φ wp‖ ≤ Φ ∧ ∀ v ∈ ({w,wp} : Set ℂ), ‖curvedRoot a b χ v‖ ≤ R₀) :
    let Pu := firstModeUpperCircleValue q ρ a b d χ chart φ
    let P := fun w => if lower then lowerParametrixReflection Pu w else Pu w
    ∃ Bp Bn : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖(P w)⁻¹‖ ≤ Bp ∧ ‖firstModeOuterModelInv a b d χ w‖ ≤ Bn := by
  intro Pu P
  have hb : 0 < b := (hs.trans_le hsρ).trans hρb
  have hr : 0 < s/2 := by positivity
  obtain ⟨κ,T,Cr,CA,hκ,hAT⟩ :=
    actual_regular_circle_ambient_chart_and_Airy_caps hq Q DC lower hs
      (hsρ.trans hρR) ((mul_le_mul_of_nonneg_left hsρ Q.U_pos.le).trans hρS) hr hRef
  have hNear := actual_regular_circle_ambient_tube_tip_guards lower hs (hsρ.trans_lt hρb) hM
    ⟨HS.graph.left_end,HS.graph.right_end⟩ hEven hCircle
  let c₀ := max 0 (max B (2*G/η)*(L+1)/2)
  let E := G/2+R₀*c₀
  let N := 2*Real.exp (szegoInfinityExponentCap G L)*Real.exp E*quarterLensBound 1 (4*b) (s/2)
  let F := Real.exp (G/2)
  let Gexit := 1+Real.exp G*Real.exp ((q:ℝ)*Φ)
  refine ⟨Gexit*F*Cr*CA*((2*d7B0GrowthConstant κ T)/(s/2)^(1/4:ℝ))*F*N,N,?_⟩
  filter_upwards [hNear,hAT,hCost] with w hw hwAir hwCost
  intro hwOff
  let wp := if lower then conj w else w
  obtain ⟨hPhase,hRoot⟩ := hwCost hwOff
  have hCap (v : ℂ) (hv : v ∈ ({w,wp} : Set ℂ)) :
      ‖(↑(firstModeOuterUnit a b d χ v)⁻¹ : Mat)‖ ≤ N ∧
      ‖(firstModeHalfWeightUnit d v : Mat)‖ ≤ F ∧
      ‖(↑(firstModeHalfWeightUnit d v)⁻¹ : Mat)‖ ≤ F := by
    obtain ⟨hTube0,hOff,h1,h2,h3,h4⟩ := hw hwOff v hv
    have hTube : v ∈ physicalCutTube (curvedCut b χ) (M*ρ) := by
      change infDist v (curvedCut b χ) < M*s at hTube0
      exact hTube0.trans_le (mul_le_mul_of_nonneg_left hsρ (by linarith only [hM]))
    obtain ⟨hn,hf,hfi⟩ := firstMode_D7_value_caps_off_cut_in_tube HS hr (by positivity)
      hTube hOff h1 h2 h3 h4
    refine ⟨hn.trans ?_,hf,hfi⟩
    have hexp : G/2+‖curvedRoot a b χ v‖*(max B (2*G/η)*(L+1)/2) ≤ E := by
      change _ ≤ G/2+R₀*c₀
      have hm : ‖curvedRoot a b χ v‖*(max B (2*G/η)*(L+1)/2) ≤ R₀*c₀ :=
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hRoot v hv) (le_max_left _ _))
      linarith only [hm]
    have hQL : 0 ≤ quarterLensBound 1 (4*b) (s/2) := by unfold quarterLensBound; positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)) hQL
  have hwp : wp ∈ ({w,wp} : Set ℂ) := Or.inr (mem_singleton _)
  have hw' : w ∈ ({w,wp} : Set ℂ) := Or.inl (mem_singleton _)
  obtain ⟨hn,hf,hfi⟩ := hCap wp hwp
  have hTubeWP : wp ∈ physicalCutTube (curvedCut b χ) (M*ρ) := by
    have ht := (hw hwOff wp hwp).1
    change infDist wp (curvedCut b χ) < M*s at ht
    exact ht.trans_le (mul_le_mul_of_nonneg_left hsρ (by linarith only [hM]))
  obtain ⟨hζlo,hζhi,hRight,hAiry⟩ := hwAir
  refine ⟨?_,?_⟩
  · exact firstMode_selected_D7_inverse_norm_of_factors (q:=q) (a:=a) (b:=b) (d:=d)
      (ρ:=ρ) (χ:=χ) (chart:=chart) (φ:=φ) (r:=s/2) (κ:=κ) (T:=T) (E:=Gexit)
      lower w hr hκ hζlo hζhi hRight hAiry hf hfi hn
      (firstMode_D7_exit_inverse_norm_le q _ (HS.tube_subset hTubeWP)
        (HS.value_bound wp hTubeWP) hPhase)
  · simpa only [firstModeOuterUnit_inverse] using (hCap w hw').1

end
end Nuttall.DeficitII
