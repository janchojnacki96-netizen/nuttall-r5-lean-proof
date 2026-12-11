import Nuttall.DeficitINativeMiddleOpenedLipNormalBanks
import Nuttall.DeficitINativeMiddleLipOriginalSourceClearance
import Nuttall.DeficitIMellinActualOuterLipHContinuity

/-! Ordinary physical H normal traces on the true upward middle
arclength. The proof of fixed-label germs is B's independent
analytic result; the geometry chooses the actual labels of the
two moving physical normal paths and verifies the exterior
parametrix remains the one used. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1200000 in
/-- At the native middle-lip point (W s), the literal same-c H
row outside the two endpoint disks has the two correctly labelled
physical normal limits. The same normal is used by D's source
kernel. Nothing is inferred about the endpoint turning pieces. -/
theorem actual_mellin_native_middle_lip_H_normal_banks
    {q p : ℕ} (hq : 0<q) (c : Fin p→ℂ) (t : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam dTube ρ δ Kmax M Xr L η B Gcap Lnative y₀ y₁ Vnative s xp : ℝ}
    {χ left right : ℝ→ℝ} {W : ℝ→ℂ} {v : ℂ}
    (ell : ℂ) (leftLip : Bool) (εo : ℝ) (hεo : εo=1 ∨ εo= -1)
    (D : CauchyPhysicalGraphHeightBudget W (if leftLip then left else right) Lnative y₀ y₁ Vnative)
    (hs : s∈Ioo 0 Lnative) (hW : HasDerivAt W v s)
    (hXp : HasDerivAt (if leftLip then left else right) xp (W s).im)
    (hL : ContinuousAt left (W s).im) (hR : ContinuousAt right (W s).im)
    (hχc : ContinuousAt χ (W s).im)
    (hOrder : left (W s).im<χ (W s).im ∧ χ (W s).im<right (W s).im)
    (hExterior : ρ<‖W s-cartPoint a b‖ ∧ ρ<‖W s-cartPoint a (-b)‖)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hLowerHeight : -b≤y₀) (hUpperHeight : y₁≤b)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    {Tube Wdomain Guard : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) Tube Wdomain Guard) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let Hfix (r : Option Bool) (w : ℂ) :=
      physicalMellinLensRow r q p a b u h R lam d ε χ c ell w ᵥ* physicalMellinOuterModelInv a b d χ w
    let H (w : ℂ) := Hfix (openedGraphLipRegion left right χ w) w
    let rPlus : Option Bool := if leftLip then none else some false
    let rMinus : Option Bool := if leftLip then some true else none
    dTube=d → 128≤d*a → 128≤d*(W s).re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    ∀ τ : ℝ, τ=1 ∨ τ= -1 →
      let Z := openedLipPhysicalNormal (W s) v (εo*τ)
      (∀ᶠ r in 𝓝[>] (0:ℝ), ρ<‖Z r-cartPoint a b‖ ∧ ρ<‖Z r-cartPoint a (-b)‖) ∧
      Tendsto (fun r => H (Z r)) (𝓝[>] (0:ℝ))
        (𝓝 (Hfix (if εo*τ=1 then rPlus else rMinus) (W s))) := by
  intro ε d Hfix H rPlus rMinus hEq hBase hClear hIntegrable τ hτ Z
  obtain ⟨_,hCut,hOff⟩ := D.middleLip_off_original_source leftLip hs hLowerHeight hUpperHeight hOrder hEnds
  have hFixed (r : Option Bool) : ContinuousAt (Hfix r) (W s) :=
    actual_mellin_outer_lip_fixed_label_H_continuousAt hq c t hX (R:=R)
      ell r hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight hCut hOff HT HS
      hEq hBase hClear hIntegrable
  have hNormal := D.openedLipNormal_limit Hfix leftLip εo τ hεo hτ hs hW hXp
    hL hR hχc hOrder (hFixed rPlus) (hFixed rMinus)
  have hZ : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 (W s)) :=
    openedLipPhysicalNormal_tendsto (W s) v (εo*τ)
  have hDist (w : ℂ) : Tendsto (fun r : ℝ => ‖Z r-w‖) (𝓝[>] (0:ℝ)) (𝓝 ‖W s-w‖) :=
    ((continuous_id.sub continuous_const).norm.tendsto (W s)).comp hZ
  refine ⟨?_,?_⟩
  · filter_upwards [(hDist (cartPoint a b)).eventually (Ioi_mem_nhds hExterior.1),
      (hDist (cartPoint a (-b))).eventually (Ioi_mem_nhds hExterior.2)] with r h1 h2
    exact ⟨h1,h2⟩
  · exact hNormal

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_native_middle_lip_H_normal_banks
