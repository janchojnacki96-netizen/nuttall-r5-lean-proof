import Nuttall.DeficitIMellinActualMiddleClosedFacesKFlux
import Nuttall.DeficitIMellinActualMiddleInnerLipCompletion

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory HomogeneousRow TruncatedDeformation
open PhysicalCutClearance OuterLog SzegoLocalTubeBound CurvedRoot
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1500000 in
/-- Exact side-flux sum for the four actual trimmed middle faces.
The two outside faces have literal unopened H; the inner faces
have their actual completed left/right H. Their common auxiliary K
terms cancel; at each true lip the two surviving terms are precisely
the signed raw Plus/Minus pair, not an assumed full contour jump.
The horizontal face terms are unchanged by this identity. -/
theorem actual_mellin_middle_four_faces_side_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β frameL frameR : ℝ} {χ χ₂ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hαβ : α<β)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (hLeft : ∀ y∈Icc α β, a≤χ y-ρ)
    (hχm : Measurable χ)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (w : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let lipL := fun y => χ y-ρ
    let lipR := fun y => χ y+ρ
    let SL := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (lipL z.im) (χ z.im)}
    let SR := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (χ z.im) (lipR z.im)}
    let H := fun r z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let AL := extendFrom SL (fun z => H (some true) z j)
      let AR := extendFrom SR (fun z => H (some false) z j)
      let F := fun (g : ℂ→ℂ) (x : ℝ→ℝ) =>
        graphUpward (fun z => g z/(z-w)) α β x (deriv χ)
      let raw := fun r z => H r z j
      let outer := fun (frame : ℝ) =>
        graphUpward (fun z => raw none z/(z-w)) α β (fun _=>frame) (fun _=>0)
      (F (raw none) lipL - outer frameL) + (F AL χ - F AL lipL) +
          (F AR lipR-F AR χ) + (outer frameR-F (raw none) lipR) =
        (outer frameR-outer frameL) +
          (F (raw none) lipL-F (raw (some true)) lipL) +
          (F (raw (some false)) lipR-F (raw none) lipR) := by
  intro ε d ell lipL lipR SL SR H hdEq hClearA hCal hg j AL AR F raw outer
  have hK := (actual_mellin_middle_closed_faces_cancel_K_flux
    hq τ hX c hu hh hb hρ hαβ ha hb₂ hDegree hY hLeft hχm hχ₁ hχ₁C hχ₂
    HS hdEq hClearA hCal hg j).2 w
  have hL := (actual_mellin_middle_inner_completed_lip_matches_raw (R:=R)
    hq τ hX c hu hh hb hρ hαβ ha hb₂ hDegree hY hLeft HT HS ell true
    hdEq hClearA hg j).2 w
  have hR := (actual_mellin_middle_inner_completed_lip_matches_raw (R:=R)
    hq τ hX c hu hh hb hρ hαβ ha hb₂ hDegree hY hLeft HT HS ell false
    hdEq hClearA hg j).2 w
  change F AL χ=F AR χ at hK
  change F AL lipL=F (raw (some true)) lipL at hL
  change F AR lipR=F (raw (some false)) lipR at hR
  rw [hK,hL,hR]
  abel

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_middle_four_faces_side_flux
