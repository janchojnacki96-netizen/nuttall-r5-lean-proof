import Nuttall.DeficitIMellinActualMiddleExteriorPanel
import Nuttall.DeficitIMellinActualMiddleExteriorPanelsAcrossReal
import Nuttall.DeficitICauchyPhysicalClosedBandFaceWeightedFlux

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1300000 in
/-- Exact weighted CCW flux on either of the two exterior neighbors
of the middle lens strips. One wall is the true native middle lip
χ±ρ; the other is the literal constant artificial frame. The same
unopened row is analytic on the whole closed panel, including the
true lip bank and arbitrarily far-left evaluation points. -/
private theorem actual_mellin_middle_exterior_closed_panel_flux_of_analytic
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β frame : ℝ} {χ χ₂ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hb : 0<b) (hρ : 0<ρ) (hαβ : α<β)
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (hχ₁ : ∀ y∈Icc α β, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Icc α β))
    (hχ₂ : ∀ y∈Ioo α β, HasDerivAt (deriv χ) (χ₂ y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w : ℂ) (leftPanel : Bool) (hwα : w.im≠α) (hwβ : w.im≠β)
    (hFrame : ∀ y∈Icc α β, if leftPanel then frame<χ y-ρ else χ y+ρ<frame)
    (hFrameOff : w.re≠frame)
    (hLipOff : w.re ≠ (if leftPanel then χ w.im-ρ else χ w.im+ρ)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun z => physicalMellinLensRow none q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    let xL := fun y => if leftPanel then frame else χ y+ρ
    let xR := fun y => if leftPanel then χ y-ρ else frame
    let dL := fun y => if leftPanel then 0 else deriv χ y
    let dR := fun y => if leftPanel then deriv χ y else 0
    let S := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (xL z.im) (xR z.im)}
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ j : Fin 2, AnalyticOnNhd ℂ (fun z => H z j)
      {z : ℂ | z.im∈Icc α β ∧ (z.re≤χ z.im-ρ ∨ χ z.im+ρ≤z.re)}) →
    ∀ j : Fin 2,
      let f := fun z : ℂ => H z j/(z-w)
      let flux := graphHorizontal f α (xL α) (xR α) - graphHorizontal f β (xL β) (xR β) +
        graphUpward f α β xR dR - graphUpward f α β xL dL
      (w∈S → flux=(2*(Real.pi:ℂ)*I)*H w j) ∧ (w∉S → flux=0) := by
  intro ε d H xL xR dL dR S hdEq hClearA hg hAnalytic j f flux
  let x : Fin 2→ℝ→ℝ := ![xL,xR]
  let x₁ : Fin 2→ℝ→ℝ := ![dL,dR]
  let x₂ : Fin 2→ℝ→ℝ :=
    ![fun y => if leftPanel then 0 else χ₂ y,fun y => if leftPanel then χ₂ y else 0]
  have hHg := hAnalytic j
  have hS (i : Fin 1) : physicalHorizontalStripFace x α β i=S := by
    have e : i=0 := Subsingleton.elim _ _
    subst i
    rfl
  have hOrd (y : ℝ) (hy : y∈Icc α β) : xL y<xR y := by
    cases leftPanel <;> exact hFrame y hy
  have hOrder : ∀ y∈Icc α β, StrictMono (fun e : Fin 2 => x e y) := by
    intro y hy e₁ e₂ he
    fin_cases e₁ <;> fin_cases e₂
    · exact (lt_irrefl _ he).elim
    · exact hOrd y hy
    · change (1:ℕ)<0 at he
      omega
    · exact (lt_irrefl _ he).elim
  have hD : ∀ e y, y∈Icc α β → HasDerivAt (x e) (x₁ e y) y := by
    intro e y hy
    fin_cases e <;> cases leftPanel
    · exact (hχ₁ y hy).add_const ρ
    · exact hasDerivAt_const y frame
    · exact hasDerivAt_const y frame
    · exact (hχ₁ y hy).sub_const ρ
  have hc : ∀ e, ContinuousOn (x₁ e) (Icc α β) := by
    intro e
    fin_cases e <;> cases leftPanel
    · exact hχ₁C
    · exact continuousOn_const
    · exact continuousOn_const
    · exact hχ₁C
  have hD₂ : ∀ e y, y∈Ioo α β → HasDerivAt (x₁ e) (x₂ e y) y := by
    intro e y hy
    fin_cases e <;> cases leftPanel
    · exact hχ₂ y hy
    · exact hasDerivAt_const y (0:ℝ)
    · exact hasDerivAt_const y (0:ℝ)
    · exact hχ₂ y hy
  have hPanel (i : Fin 1) : physicalClosedHorizontalStripFace x α β i ⊆
      {z : ℂ | z.im∈Icc α β ∧ (z.re≤χ z.im-ρ ∨ χ z.im+ρ≤z.re)} := by
    have e : i=0 := Subsingleton.elim _ _
    subst i
    intro z hz
    change z.im∈Icc α β ∧ z.re∈Icc (xL z.im) (xR z.im) at hz
    refine ⟨hz.1,?_⟩
    cases leftPanel
    · exact Or.inr hz.2.1
    · exact Or.inl hz.2.2
  have hDiff (i : Fin 1) : DifferentiableOn ℂ (fun z => H z j) (physicalHorizontalStripFace x α β i) :=
    (hHg.mono (fun z hz => hPanel i ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩)).differentiableOn
  have hEdge (e : Fin 2) : w.re≠x e w.im := by
    fin_cases e <;> cases leftPanel
    · exact hLipOff
    · exact hFrameOff
    · exact hFrameOff
    · exact hLipOff
  have T := physical_closed_height_band_face_weighted_flux hαβ.le x x₁ x₂
    (fun _ z => H z j) w hD hc hD₂ hOrder (fun i => (hHg.mono (hPanel i)).continuousOn)
    hDiff hwβ hwα hEdge (0:Fin 1)
  constructor
  · intro hw
    have hw' : w∈physicalHorizontalStripFace x α β (0:Fin 1) := by rwa [hS]
    have hV := T.1 hw'
    change flux=(2*(Real.pi:ℂ)*I)*H w j at hV
    exact hV
  · intro hw
    have hw' : w∉physicalHorizontalStripFace x α β (0:Fin 1) := by rwa [hS]
    have hV := T.2 hw'
    change flux=0 at hV
    exact hV


set_option maxHeartbeats 2100000 in
/-- Legacy nonreal-domain specialization. -/
theorem actual_mellin_middle_exterior_closed_panel_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β frame : ℝ} {χ χ₂ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hb : 0<b) (hρ : 0<ρ) (hαβ : α<β)
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ)) (hIm : (0:ℝ)∉Icc α β)
    (hχ₁ : ∀ y∈Icc α β, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Icc α β))
    (hχ₂ : ∀ y∈Ioo α β, HasDerivAt (deriv χ) (χ₂ y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w : ℂ) (leftPanel : Bool) (hwα : w.im≠α) (hwβ : w.im≠β)
    (hFrame : ∀ y∈Icc α β, if leftPanel then frame<χ y-ρ else χ y+ρ<frame)
    (hFrameOff : w.re≠frame)
    (hLipOff : w.re ≠ (if leftPanel then χ w.im-ρ else χ w.im+ρ)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun z => physicalMellinLensRow none q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    let xL := fun y => if leftPanel then frame else χ y+ρ
    let xR := fun y => if leftPanel then χ y-ρ else frame
    let dL := fun y => if leftPanel then 0 else deriv χ y
    let dR := fun y => if leftPanel then deriv χ y else 0
    let S := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (xL z.im) (xR z.im)}
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let f := fun z : ℂ => H z j/(z-w)
      let flux := graphHorizontal f α (xL α) (xR α) - graphHorizontal f β (xL β) (xR β) +
        graphUpward f α β xR dR - graphUpward f α β xL dL
      (w∈S → flux=(2*(Real.pi:ℂ)*I)*H w j) ∧ (w∉S → flux=0) := by
  intro ε d H xL xR dL dR S hdEq hClearA hg
  exact actual_mellin_middle_exterior_closed_panel_flux_of_analytic (h:=h) (R:=R) (lam:=lam) (frame:=frame)
    hq τ hX c hu hb hρ hαβ hY hχ₁ hχ₁C hχ₂ HT HS ell w leftPanel hwα hwβ
    hFrame hFrameOff hLipOff hdEq hClearA hg
    (actual_mellin_middle_exterior_none_analytic_on_panel
      (h:=h) (R:=R) (lam:=lam) hq τ hX c hu hb hρ hY hIm HT HS ell hdEq hClearA hg)

set_option maxHeartbeats 2100000 in
/-- Literal unopened exterior panel closed flux on a slab possibly crossing y=0. -/
theorem actual_mellin_middle_exterior_closed_panel_flux_across_real
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β frame : ℝ} {χ χ₂ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (haPhys : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (hb : 0<b) (hρ : 0<ρ) (hαβ : α<β)
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (hχ₁ : ∀ y∈Icc α β, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Icc α β))
    (hχ₂ : ∀ y∈Ioo α β, HasDerivAt (deriv χ) (χ₂ y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w : ℂ) (leftPanel : Bool) (hwα : w.im≠α) (hwβ : w.im≠β)
    (hFrame : ∀ y∈Icc α β, if leftPanel then frame<χ y-ρ else χ y+ρ<frame)
    (hFrameOff : w.re≠frame)
    (hLipOff : w.re ≠ (if leftPanel then χ w.im-ρ else χ w.im+ρ)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun z => physicalMellinLensRow none q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    let xL := fun y => if leftPanel then frame else χ y+ρ
    let xR := fun y => if leftPanel then χ y-ρ else frame
    let dL := fun y => if leftPanel then 0 else deriv χ y
    let dR := fun y => if leftPanel then deriv χ y else 0
    let S := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (xL z.im) (xR z.im)}
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let f := fun z : ℂ => H z j/(z-w)
      let flux := graphHorizontal f α (xL α) (xR α) - graphHorizontal f β (xL β) (xR β) +
        graphUpward f α β xR dR - graphUpward f α β xL dL
      (w∈S → flux=(2*(Real.pi:ℂ)*I)*H w j) ∧ (w∉S → flux=0) := by
  intro ε d H xL xR dL dR S hdEq hClearA hg
  exact actual_mellin_middle_exterior_closed_panel_flux_of_analytic (h:=h) (R:=R) (lam:=lam) (frame:=frame)
    hq τ hX c hu hb hρ hαβ hY hχ₁ hχ₁C hχ₂ HT HS ell w leftPanel hwα hwβ
    hFrame hFrameOff hLipOff hdEq hClearA hg
    (actual_mellin_middle_exterior_none_analytic_on_panel_across_real
      (h:=h) (R:=R) (lam:=lam) hq τ hX c hu hh haPhys hb₂ hDegree hb hρ hY HT HS ell hdEq hClearA hg)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_middle_exterior_closed_panel_flux
#print axioms Nuttall.DeficitI.actual_mellin_middle_exterior_closed_panel_flux_across_real
