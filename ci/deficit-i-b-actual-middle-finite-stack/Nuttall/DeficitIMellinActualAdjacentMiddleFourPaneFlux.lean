import Nuttall.DeficitIMellinActualMiddleFourPaneSlabFlux
import Nuttall.DeficitIMellinActualMiddleLensSharedHorizontalFlux

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound Finset
open scoped Topology Matrix BigOperators
noncomputable section

private theorem middleJoinSlice_mem_closure
    (L R : ℝ→ℝ) {a b y x : ℝ} (hab : a<b) (hy : y∈Icc a b)
    (hL : ContinuousOn L (Icc a b)) (hR : ContinuousOn R (Icc a b))
    (hWidth : ∀ t∈Icc a b, L t<R t) (hx : x∈Icc (L y) (R y)) :
    (x:ℂ)+(y:ℂ)*I ∈ closure {z : ℂ | z.im∈Ioo a b ∧ z.re∈Ioo (L z.im) (R z.im)} := by
  let g : Fin 2→ℝ→ℝ := ![L,R]
  have T := physical_closed_band_face_subset_closure g hab (0 : Fin 1) hL hR hWidth
  change (x:ℂ)+(y:ℂ)*I ∈ closure (physicalHorizontalStripFace g a b (0:Fin 1))
  apply T
  change ((x:ℂ)+(y:ℂ)*I).im∈Icc a b ∧
    ((x:ℂ)+(y:ℂ)*I).re∈Icc (L (((x:ℂ)+(y:ℂ)*I).im)) (R (((x:ℂ)+(y:ℂ)*I).im))
  simpa [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] using And.intro hy hx

set_option maxHeartbeats 2400000 in
/-- Exact shared-slice identity for the same four physical panels;
the matching slice is allowed to be the real axis. -/
theorem actual_mellin_middle_four_pane_shared_slice_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α μ β frameL frameR : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hαμ : α<μ) (hμβ : μ<β)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (hLeft : ∀ y∈Icc α β, a≤χ y-ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (w : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let gL := fun _ : ℝ => frameL
    let gR := fun _ : ℝ => frameR
    let lipL := fun y => χ y-ρ
    let lipR := fun y => χ y+ρ
    let S := fun α β (x x' : ℝ→ℝ) =>
      {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (x z.im) (x' z.im)}
    let H := fun r z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let raw := fun r z => H r z j
      let AL := fun α β => extendFrom (S α β lipL χ) (raw (some true))
      let AR := fun α β => extendFrom (S α β χ lipR) (raw (some false))
      let Wt := fun (f : ℂ→ℂ) z => f z/(z-w)
      let hor := fun f y (x x' : ℝ→ℝ) => graphHorizontal (Wt f) y (x y) (x' y)
      let hor4 := fun a b y =>
        hor (raw none) y gL lipL + hor (AL a b) y lipL χ +
        hor (AR a b) y χ lipR + hor (raw none) y lipR gR
      hor4 α μ μ = hor4 μ β μ := by
  intro ε d ell gL gR lipL lipR S H hdEq hA hg j raw AL AR Wt hor hor4
  have hSubL : Icc α μ ⊆ Icc α β := Icc_subset_Icc_right hμβ.le
  have hSubR : Icc μ β ⊆ Icc α β := Icc_subset_Icc_left hαμ.le
  have hμL : μ∈Icc α μ := ⟨hαμ.le,le_rfl⟩
  have hμR : μ∈Icc μ β := ⟨le_rfl,hμβ.le⟩
  have hμ : μ∈Icc α β := ⟨hαμ.le,hμβ.le⟩
  have hχC : ContinuousOn χ (Icc α β) := HS.graph.graph_cont.mono (by
    intro y hy
    have e := hY hy
    exact ⟨by linarith only [e.1,hρ],by linarith only [e.2,hρ]⟩)
  have hLL : ContinuousOn lipL (Icc α β) := hχC.sub continuousOn_const
  have hRR : ContinuousOn lipR (Icc α β) := hχC.add continuousOn_const
  have hLW (y : ℝ) : lipL y<χ y := sub_lt_self _ hρ
  have hRW (y : ℝ) : χ y<lipR y := lt_add_of_pos_right _ hρ
  have eL : hor (AL α μ) μ lipL χ = hor (AL μ β) μ lipL χ := by
    have hB (x : ℝ) (hx : x∈uIcc (lipL μ) (χ μ)) :
        (x:ℂ)+(μ:ℂ)*I∈closure (S α μ lipL χ) :=
      middleJoinSlice_mem_closure lipL χ hαμ hμL (hLL.mono hSubL) (hχC.mono hSubL)
        (fun y _ => hLW y) (by simpa only [uIcc_of_le (hLW μ).le] using hx)
    have hU (x : ℝ) (hx : x∈uIcc (lipL μ) (χ μ)) :
        (x:ℂ)+(μ:ℂ)*I∈closure (S μ β lipL χ) :=
      middleJoinSlice_mem_closure lipL χ hμβ hμR (hLL.mono hSubR) (hχC.mono hSubR)
        (fun y _ => hLW y) (by simpa only [uIcc_of_le (hLW μ).le] using hx)
    exact actual_mellin_middle_lens_shared_horizontal_flux (R:=R) hq τ hX c
      hu hh hb hρ ha hb₂ hDegree (hY hμ) (hLeft μ hμ) HT HS ell w true
      (fun x hx => by
        simpa only [if_true, lipL, uIcc_of_le (hLW μ).le] using hx)
      hB hU hdEq hA hg j
  have eR : hor (AR α μ) μ χ lipR = hor (AR μ β) μ χ lipR := by
    have hB (x : ℝ) (hx : x∈uIcc (χ μ) (lipR μ)) :
        (x:ℂ)+(μ:ℂ)*I∈closure (S α μ χ lipR) :=
      middleJoinSlice_mem_closure χ lipR hαμ hμL (hχC.mono hSubL) (hRR.mono hSubL)
        (fun y _ => hRW y) (by simpa only [uIcc_of_le (hRW μ).le] using hx)
    have hU (x : ℝ) (hx : x∈uIcc (χ μ) (lipR μ)) :
        (x:ℂ)+(μ:ℂ)*I∈closure (S μ β χ lipR) :=
      middleJoinSlice_mem_closure χ lipR hμβ hμR (hχC.mono hSubR) (hRR.mono hSubR)
        (fun y _ => hRW y) (by simpa only [uIcc_of_le (hRW μ).le] using hx)
    exact actual_mellin_middle_lens_shared_horizontal_flux (R:=R) hq τ hX c
      hu hh hb hρ ha hb₂ hDegree (hY hμ) (hLeft μ hμ) HT HS ell w false
      (fun x hx => by
        simpa only [Bool.false_eq_true, if_false, lipR, uIcc_of_le (hRW μ).le] using hx)
      hB hU hdEq hA hg j
  change hor (raw none) μ gL lipL + hor (AL α μ) μ lipL χ +
      hor (AR α μ) μ χ lipR + hor (raw none) μ lipR gR =
      hor (raw none) μ gL lipL + hor (AL μ β) μ lipL χ +
      hor (AR μ β) μ χ lipR + hor (raw none) μ lipR gR
  rw [eL,eR]

set_option maxHeartbeats 2400000 in
/-- Two genuinely adjacent trimmed middle slabs, with the same physical
moments and labels. The auxiliary K and the common horizontal slice
both cancel. The poles of both slabs remain explicit, and the true
upward raw lip flux and exterior frame contributions are not dropped.
No event gap or whole-contour representation is asserted. -/
theorem actual_mellin_adjacent_middle_four_pane_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α μ β frameL frameR : ℝ} {χ χ₂ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hαμ : α<μ) (hμβ : μ<β)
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
    (w : ℂ) (hwα : w.im≠α) (hwμ : w.im≠μ) (hwβ : w.im≠β)
    (hw0 : w.re≠frameL) (hw1 : w.re≠χ w.im-ρ) (hw2 : w.re≠χ w.im)
    (hw3 : w.re≠χ w.im+ρ) (hw4 : w.re≠frameR) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let gL := fun _ : ℝ => frameL
    let gR := fun _ : ℝ => frameR
    let lipL := fun y => χ y-ρ
    let lipR := fun y => χ y+ρ
    let S := fun α β (x x' : ℝ→ℝ) =>
      {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (x z.im) (x' z.im)}
    let H := fun r z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let raw := fun r z => H r z j
      let AL := fun α β => extendFrom (S α β lipL χ) (raw (some true))
      let AR := fun α β => extendFrom (S α β χ lipR) (raw (some false))
      let Wt := fun (f : ℂ→ℂ) z => f z/(z-w)
      let hor := fun f y (x x' : ℝ→ℝ) => graphHorizontal (Wt f) y (x y) (x' y)
      let hor4 := fun a b y =>
        hor (raw none) y gL lipL + hor (AL a b) y lipL χ +
        hor (AR a b) y χ lipR + hor (raw none) y lipR gR
      let edge := fun a b f x => graphUpward (Wt f) a b x (deriv χ)
      let frame := fun a b x => graphUpward (Wt (raw none)) a b x (fun _=>0)
      let vert := fun a b => (frame a b gR-frame a b gL) +
          (edge a b (raw none) lipL-edge a b (raw (some true)) lipL) +
          (edge a b (raw (some false)) lipR-edge a b (raw none) lipR)
      let m := fun (T : Set ℂ) (f : ℂ→ℂ) => by
        classical
        exact if w∈T then (2*(Real.pi:ℂ)*I)*f w else 0
      let mass := fun a b => m (S a b gL lipL) (raw none) +
        m (S a b lipL χ) (raw (some true)) + m (S a b χ lipR) (raw (some false)) +
        m (S a b lipR gR) (raw none)
      mass α μ + mass μ β =
        hor4 α μ α - hor4 μ β β + (vert α μ + vert μ β) := by
  intro ε d ell gL gR lipL lipR S H hdEq hA hCal hg j raw AL AR Wt hor hor4 edge frame vert m mass
  classical
  have hαβ := hαμ.trans hμβ
  have hSubL : Icc α μ ⊆ Icc α β := Icc_subset_Icc_right hμβ.le
  have hSubR : Icc μ β ⊆ Icc α β := Icc_subset_Icc_left hαμ.le
  have Hμ : hor4 α μ μ = hor4 μ β μ :=
    actual_mellin_middle_four_pane_shared_slice_flux (R:=R) (frameL:=frameL) (frameR:=frameR)
      hq τ hX c hu hh hb hρ hαμ hμβ ha hb₂ hDegree hY hLeft HT HS w hdEq hA hg j
  have noZeroL : (0:ℝ)∉Icc α μ := fun hy => hIm (hSubL hy)
  have noZeroR : (0:ℝ)∉Icc μ β := fun hy => hIm (hSubR hy)
  have fL := actual_mellin_middle_four_pane_trimmed_slab_flux
    (frameL:=frameL) (frameR:=frameR)
    hq τ hX c hu hh hb hρ hαμ ha hb₂ hDegree (hSubL.trans hY) noZeroL
    (fun y hy => hLeft y (hSubL hy)) (fun y hy => hFrameL y (hSubL hy))
    (fun y hy => hFrameR y (hSubL hy)) hχm hχ₁ hχ₁C hχ₂ HT HS w hwα hwμ hw0 hw1 hw2 hw3 hw4
    hdEq hA hCal hg j
  have fR := actual_mellin_middle_four_pane_trimmed_slab_flux
    (frameL:=frameL) (frameR:=frameR)
    hq τ hX c hu hh hb hρ hμβ ha hb₂ hDegree (hSubR.trans hY) noZeroR
    (fun y hy => hLeft y (hSubR hy)) (fun y hy => hFrameL y (hSubR hy))
    (fun y hy => hFrameR y (hSubR hy)) hχm hχ₁ hχ₁C hχ₂ HT HS w hwμ hwβ hw0 hw1 hw2 hw3 hw4
    hdEq hA hCal hg j
  have F (a b : ℝ)
      (e : mass a b =
        (hor (raw none) a gL lipL - hor (raw none) b gL lipL) +
        (hor (AL a b) a lipL χ - hor (AL a b) b lipL χ) +
        (hor (AR a b) a χ lipR - hor (AR a b) b χ lipR) +
        (hor (raw none) a lipR gR - hor (raw none) b lipR gR) + vert a b) :
      mass a b = hor4 a b a - hor4 a b b + vert a b := by
    rw [e]
    dsimp only [hor4]
    abel
  rw [F α μ fL,F μ β fR,Hμ]
  abel

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_adjacent_middle_four_pane_flux

#print axioms Nuttall.DeficitI.actual_mellin_middle_four_pane_shared_slice_flux
