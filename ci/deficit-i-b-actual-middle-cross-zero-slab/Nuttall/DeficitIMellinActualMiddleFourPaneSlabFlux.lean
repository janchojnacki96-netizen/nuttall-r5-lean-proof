import Nuttall.DeficitIMellinActualLeftMiddleClosedFlux
import Nuttall.DeficitIMellinActualRightMiddleClosedFlux
import Nuttall.DeficitIMellinActualMiddleExteriorClosedPanel
import Nuttall.DeficitIMellinActualMiddleFourFacesSideFlux

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2100000 in
/-- The four actual closed middle faces of one non-real trimmed
slab. Sum their Cauchy residues, cancel the true auxiliary K shared
bank and retain precisely the two physical upward lip jumps and
the external frame. Horizontal terms remain explicit: they may be
matched to neighboring slabs only after ordinary slice agreement.
This is neither a full contour identity nor an event-gap limit. -/
theorem actual_mellin_middle_four_pane_trimmed_slab_flux_across_real
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β frameL frameR : ℝ} {χ χ₂ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hαβ : α<β)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (hLeft : ∀ y∈Icc α β, a≤χ y-ρ)
    (hFrameL : ∀ y∈Icc α β, frameL<χ y-ρ) (hFrameR : ∀ y∈Icc α β, χ y+ρ<frameR)
    (hχm : Measurable χ)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (w : ℂ) (hwα : w.im≠α) (hwβ : w.im≠β)
    (hw0 : w.re≠frameL) (hw1 : w.re≠χ w.im-ρ) (hw2 : w.re≠χ w.im)
    (hw3 : w.re≠χ w.im+ρ) (hw4 : w.re≠frameR) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let gL := fun _ : ℝ => frameL
    let gR := fun _ : ℝ => frameR
    let lipL := fun y => χ y-ρ
    let lipR := fun y => χ y+ρ
    let strip := fun (x x' : ℝ→ℝ) => {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (x z.im) (x' z.im)}
    let H := fun r z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let raw := fun r z => H r z j
      let AL := extendFrom (strip lipL χ) (raw (some true))
      let AR := extendFrom (strip χ lipR) (raw (some false))
      let Wt := fun (f : ℂ→ℂ) z => f z/(z-w)
      let edge := fun f x => graphUpward (Wt f) α β x (deriv χ)
      let frame := fun x => graphUpward (Wt (raw none)) α β x (fun _=>0)
      let hterm := fun f (x x' : ℝ→ℝ) =>
        graphHorizontal (Wt f) α (x α) (x' α) - graphHorizontal (Wt f) β (x β) (x' β)
      let m := fun (S : Set ℂ) (f : ℂ→ℂ) => by
        classical
        exact if w∈S then (2*(Real.pi:ℂ)*I)*f w else 0
      m (strip gL lipL) (raw none) + m (strip lipL χ) (raw (some true)) +
          m (strip χ lipR) (raw (some false)) + m (strip lipR gR) (raw none) =
        hterm (raw none) gL lipL + hterm AL lipL χ + hterm AR χ lipR +
          hterm (raw none) lipR gR +
        ((frame gR-frame gL) +
          (edge (raw none) lipL-edge (raw (some true)) lipL) +
          (edge (raw (some false)) lipR-edge (raw none) lipR)) := by
  intro ε d ell gL gR lipL lipR strip H hdEq hClearA hCal hg j raw AL AR Wt edge frame hterm m
  classical
  have hBand : Icc α β ⊆ Ioo (-b) b := by
    intro y hy
    have T := hY hy
    exact ⟨by linarith only [T.1,hρ],by linarith only [T.2,hρ]⟩
  have h₀ := actual_mellin_middle_exterior_closed_panel_flux_across_real (h:=h) (R:=R) (lam:=lam) (χ₂:=χ₂) (frame:=frameL)
    hq τ hX c hu hh ha hb₂ hDegree hb hρ hαβ hY (fun y hy => hχ₁ y (hBand hy)) (hχ₁C.mono hBand)
    (fun y hy => hχ₂ y (hBand (Ioo_subset_Icc_self hy))) HT HS ell w true hwα hwβ
    hFrameL hw0 hw1 hdEq hClearA hg j
  have h₁ := actual_mellin_left_middle_closed_face_flux_across_real
    hq τ hX c hu hh hb hρ hαβ ha hb₂ hDegree hY hLeft hχm hχ₁ hχ₁C hχ₂ HT HS w
    hwα hwβ hw1 hw2 hdEq hClearA hCal hg j
  have h₂ := actual_mellin_right_middle_closed_face_flux_across_real
    hq τ hX c hu hh hb hρ hαβ ha hb₂ hDegree hY hχm hχ₁ hχ₁C hχ₂ HT HS w
    hwα hwβ hw2 hw3 hdEq hClearA hCal hg j
  have h₃ := actual_mellin_middle_exterior_closed_panel_flux_across_real (h:=h) (R:=R) (lam:=lam) (χ₂:=χ₂) (frame:=frameR)
    hq τ hX c hu hh ha hb₂ hDegree hb hρ hαβ hY (fun y hy => hχ₁ y (hBand hy)) (hχ₁C.mono hBand)
    (fun y hy => hχ₂ y (hBand (Ioo_subset_Icc_self hy))) HT HS ell w false hwα hwβ
    hFrameR hw4 hw3 hdEq hClearA hg j
  have hMass {S : Set ℂ} {f : ℂ→ℂ} {h : ℂ}
      (hp : w∈S → h=(2*(Real.pi:ℂ)*I)*f w) (hm : w∉S → h=0) : h=m S f := by
    by_cases hS : w∈S
    · simpa only [m,if_pos hS] using hp hS
    · simpa only [m,if_neg hS] using hm hS
  have A₀ : hterm (raw none) gL lipL + edge (raw none) lipL-frame gL =
      m (strip gL lipL) (raw none) := hMass h₀.1 h₀.2
  have A₁ : hterm AL lipL χ + edge AL χ-edge AL lipL =
      m (strip lipL χ) (raw (some true)) := hMass h₁.1 h₁.2
  have A₂ : hterm AR χ lipR + edge AR lipR-edge AR χ =
      m (strip χ lipR) (raw (some false)) := hMass h₂.1 h₂.2
  have A₃ : hterm (raw none) lipR gR + frame gR-edge (raw none) lipR =
      m (strip lipR gR) (raw none) := hMass h₃.1 h₃.2
  have hSides := actual_mellin_middle_four_faces_side_flux
    (frameL:=frameL) (frameR:=frameR) hq τ hX c hu hh hb hρ hαβ ha hb₂ hDegree
    hY hLeft hχm hχ₁ hχ₁C hχ₂ HT HS w hdEq hClearA hCal hg j
  change (edge (raw none) lipL - frame gL) + (edge AL χ-edge AL lipL) +
      (edge AR lipR-edge AR χ) + (frame gR-edge (raw none) lipR) =
    (frame gR-frame gL)+(edge (raw none) lipL-edge (raw (some true)) lipL)+
      (edge (raw (some false)) lipR-edge (raw none) lipR) at hSides
  rw [← hSides,← A₀,← A₁,← A₂,← A₃]
  abel


set_option maxHeartbeats 2100000 in
/-- Legacy nonreal-domain specialization. -/
theorem actual_mellin_middle_four_pane_trimmed_slab_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β frameL frameR : ℝ} {χ χ₂ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hαβ : α<β)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ)) (hIm : (0:ℝ)∉Icc α β)
    (hLeft : ∀ y∈Icc α β, a≤χ y-ρ)
    (hFrameL : ∀ y∈Icc α β, frameL<χ y-ρ) (hFrameR : ∀ y∈Icc α β, χ y+ρ<frameR)
    (hχm : Measurable χ)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (w : ℂ) (hwα : w.im≠α) (hwβ : w.im≠β)
    (hw0 : w.re≠frameL) (hw1 : w.re≠χ w.im-ρ) (hw2 : w.re≠χ w.im)
    (hw3 : w.re≠χ w.im+ρ) (hw4 : w.re≠frameR) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let gL := fun _ : ℝ => frameL
    let gR := fun _ : ℝ => frameR
    let lipL := fun y => χ y-ρ
    let lipR := fun y => χ y+ρ
    let strip := fun (x x' : ℝ→ℝ) => {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (x z.im) (x' z.im)}
    let H := fun r z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let raw := fun r z => H r z j
      let AL := extendFrom (strip lipL χ) (raw (some true))
      let AR := extendFrom (strip χ lipR) (raw (some false))
      let Wt := fun (f : ℂ→ℂ) z => f z/(z-w)
      let edge := fun f x => graphUpward (Wt f) α β x (deriv χ)
      let frame := fun x => graphUpward (Wt (raw none)) α β x (fun _=>0)
      let hterm := fun f (x x' : ℝ→ℝ) =>
        graphHorizontal (Wt f) α (x α) (x' α) - graphHorizontal (Wt f) β (x β) (x' β)
      let m := fun (S : Set ℂ) (f : ℂ→ℂ) => by
        classical
        exact if w∈S then (2*(Real.pi:ℂ)*I)*f w else 0
      m (strip gL lipL) (raw none) + m (strip lipL χ) (raw (some true)) +
          m (strip χ lipR) (raw (some false)) + m (strip lipR gR) (raw none) =
        hterm (raw none) gL lipL + hterm AL lipL χ + hterm AR χ lipR +
          hterm (raw none) lipR gR +
        ((frame gR-frame gL) +
          (edge (raw none) lipL-edge (raw (some true)) lipL) +
          (edge (raw (some false)) lipR-edge (raw none) lipR)) := by
  exact actual_mellin_middle_four_pane_trimmed_slab_flux_across_real (frameL:=frameL) (frameR:=frameR) hq τ hX c hu hh hb hρ hαβ ha hb₂ hDegree hY hLeft hFrameL hFrameR hχm hχ₁ hχ₁C hχ₂ HT HS w hwα hwβ hw0 hw1 hw2 hw3 hw4

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_middle_four_pane_trimmed_slab_flux
#print axioms Nuttall.DeficitI.actual_mellin_middle_four_pane_trimmed_slab_flux_across_real
