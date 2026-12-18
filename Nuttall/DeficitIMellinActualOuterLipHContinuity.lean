import Nuttall.DeficitIActualOffCutGaugeLipContinuity
import Nuttall.DeficitIMellinActualOuterInverseContinuity
import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIAiryActualCircleValueFields
import Nuttall.DeficitIPhysicalY2OffSourceHolomorphic

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix
noncomputable section

/-- Each fixed actual lip label gives an ordinary continuous H field
at a regular physical off-original-source point. The proof does
not require the point to be nonreal, so it applies also where the
central opened lips pass y=0. -/
theorem actual_mellin_outer_lip_fixed_label_H_continuousAt
    {q p : ℕ} (hq : 0 < q) (c : Fin p→ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam dTube ρ δ Kmax M Xr L η B Gcap : ℝ} {χ : ℝ→ℝ}
    (ell : ℂ) {w₀ : ℂ} (region : Option Bool)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hCut : w₀∉curvedCut b χ) (hOff : w₀∉range (physicalMomentPoint a b χ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    dTube=d → 128 ≤ d*a → 128 ≤ d*w₀.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ContinuousAt (fun w => physicalMellinLensRow region q p a b u h R lam d ε χ c ell w
      ᵥ* physicalMellinOuterModelInv a b d χ w) w₀ := by
  intro ε d hEq haClear hwClear hg
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have HT' : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) := hEq ▸ HT
  have HS' : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V W := hEq ▸ HS
  let T := curvedRoot a b χ
  let φ := fun w => phaseWithRoot a u h R lam ε w (T w)
  let f := fun w => Complex.exp (weightLog d w)
  let Wg := fun w => physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w
  have hG := actual_off_cut_gauge_and_lip_coefficient_continuousAt
    (q:=q) (p:=p) (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (d:=d) (ε:=ε)
    ell hu hh hb hd ha hb₂ hDegree hχ hEnds hRight hCut hwClear
  have hGc : ContinuousAt Wg w₀ := by
    simpa only [Wg,physicalMellinOuterExponential,rootSheet,Complex.ofReal_natCast] using hG.1
  have hG0 : Wg w₀≠0 := Complex.exp_ne_zero _
  let β := fun w => (f w)⁻¹*Complex.exp (-((q:ℂ)*φ w))
  have hβ : ContinuousAt β w₀ := hG.2.2
  have hY : ContinuousAt (fun w => physicalMellinY₂ q p a b d ε χ c w) w₀ := by
    have hRaw := (physicalY2_hasDerivAt_off_actual_source c hb hχ hEnds hOff hg).continuousAt
    have hId : (fun w => physicalHomogeneousY c a b χ q τ d w 1) =
        (fun w => physicalMellinY₂ q p a b d ε χ c w) :=
      funext (actualMellin_rawY₂_eq_physicalY₂ hq τ hX c
        (fun y hy => (hRight y hy).le) haClear)
    rwa [hId] at hRaw
  let N := physicalMellinOuterModelInv a b d χ
  have hN : ContinuousAt N w₀ :=
    (actual_mellin_outerModelInv_continuousAt_off_cut hd hρ HT' HS' hCut).1
  let U₀ := fun w => (physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w).1
  let U₁ := fun w => (physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w).2
  have hU₀ : ContinuousAt U₀ w₀ := by
    change ContinuousAt (fun w => (kernelPolynomial c).eval w/Wg w) w₀
    exact ((Polynomial.continuous _).continuousAt).div hGc hG0
  have hU₁ : ContinuousAt U₁ w₀ := by
    change ContinuousAt (fun w => physicalMellinY₂ q p a b d ε χ c w*Wg w) w₀
    exact hY.mul hGc
  let e := fun w => physicalSLensCoefficient region q (f w) (φ w)
  have he : ContinuousAt e w₀ := by
    cases region with
    | none => exact continuousAt_const
    | some r =>
      cases r
      · exact hβ
      · exact hβ.neg
  let S := fun w => physicalMellinLensRow region q p a b u h R lam d ε χ c ell w
  have hs₀ : ContinuousAt (fun w => S w 0) w₀ := hU₀.add (hU₁.mul he)
  have hs₁ : ContinuousAt (fun w => S w 1) w₀ := hU₁
  apply continuousAt_pi.2
  intro j
  change ContinuousAt (fun w => (S w ᵥ* N w) j) w₀
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  exact (hs₀.mul ((continuousAt_pi.mp ((continuousAt_pi.mp hN) 0)) j)).add
    (hs₁.mul ((continuousAt_pi.mp ((continuousAt_pi.mp hN) 1)) j))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_outer_lip_fixed_label_H_continuousAt
