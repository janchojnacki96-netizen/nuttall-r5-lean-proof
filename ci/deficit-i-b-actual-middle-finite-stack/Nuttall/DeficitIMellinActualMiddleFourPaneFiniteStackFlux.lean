import Nuttall.DeficitIMellinActualAdjacentMiddleFourPaneFlux

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix BigOperators
noncomputable section

set_option maxHeartbeats 3000000 in
/-- Exact sum over a finite stack of actual four-pane middle bands
on a common physical chart. Every artificial common slice cancels,
including any at height zero. There is no gap in this stack.
All true vertical lips, outer frame terms and residues remain
with the original orientation. -/
theorem actual_mellin_middle_four_pane_finite_stack_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap frameL frameR : ℝ} {χ χ₂ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (n : ℕ) (height : ℕ→ℝ) (hMono : Monotone height)
    (hOrder : ∀ i<n+1, height i<height (i+1))
    (hY : Icc (height 0) (height (n+1)) ⊆ Ioo (-b+ρ) (b-ρ))
    (hLeft : ∀ y∈Icc (height 0) (height (n+1)), a≤χ y-ρ)
    (hFrameL : ∀ y∈Icc (height 0) (height (n+1)), frameL<χ y-ρ) (hFrameR : ∀ y∈Icc (height 0) (height (n+1)), χ y+ρ<frameR)
    (hχm : Measurable χ)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (w : ℂ) (hwHeight : ∀ i≤n+1, w.im≠height i)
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
      (∑ i ∈ Finset.range (n+1), mass (height i) (height (i+1))) =
        hor4 (height 0) (height 1) (height 0) -
        hor4 (height n) (height (n+1)) (height (n+1)) +
        ∑ i ∈ Finset.range (n+1), vert (height i) (height (i+1)) := by
  intro ε d ell gL gR lipL lipR S H hdEq hA hCal hg j raw AL AR Wt hor hor4 edge frame vert m mass
  classical
  have hSub (i k : ℕ) (hk : k≤n+1) :
      Icc (height i) (height k) ⊆ Icc (height 0) (height (n+1)) :=
    fun _ ht => ⟨(hMono (Nat.zero_le i)).trans ht.1,ht.2.trans (hMono hk)⟩
  have hEach (i : ℕ) (hi : i<n+1) :
      mass (height i) (height (i+1)) =
        hor4 (height i) (height (i+1)) (height i) -
        hor4 (height i) (height (i+1)) (height (i+1)) +
        vert (height i) (height (i+1)) := by
    have hk : i+1≤n+1 := Nat.succ_le_of_lt hi
    have hs := hSub i (i+1) hk
    have E := actual_mellin_middle_four_pane_trimmed_slab_flux_across_real
      (frameL:=frameL) (frameR:=frameR) hq τ hX c hu hh hb hρ (hOrder i hi) ha hb₂ hDegree
      (hs.trans hY) (fun y hy => hLeft y (hs hy)) (fun y hy => hFrameL y (hs hy))
      (fun y hy => hFrameR y (hs hy)) hχm hχ₁ hχ₁C hχ₂ HT HS w
      (hwHeight i hi.le) (hwHeight (i+1) hk) hw0 hw1 hw2 hw3 hw4 hdEq hA hCal hg j
    let a := height i
    let b := height (i+1)
    change mass a b =
      (hor (raw none) a gL lipL-hor (raw none) b gL lipL) +
      (hor (AL a b) a lipL χ-hor (AL a b) b lipL χ) +
      (hor (AR a b) a χ lipR-hor (AR a b) b χ lipR) +
      (hor (raw none) a lipR gR-hor (raw none) b lipR gR) + vert a b at E
    change mass a b = hor4 a b a - hor4 a b b + vert a b
    rw [E]
    dsimp only [hor4]
    abel
  have hJoin (i : ℕ) (hi : i<n) :
      hor4 (height (i+1)) (height (i+1+1)) (height (i+1)) =
        hor4 (height i) (height (i+1)) (height (i+1)) := by
    have hi' : i<n+1 := by omega
    have hk' : i+1<n+1 := by omega
    have hk : i+1+1≤n+1 := by omega
    have hs := hSub i (i+1+1) hk
    symm
    exact actual_mellin_middle_four_pane_shared_slice_flux (R:=R) (frameL:=frameL) (frameR:=frameR)
      hq τ hX c hu hh hb hρ (hOrder i hi') (hOrder (i+1) hk') ha hb₂ hDegree
      (hs.trans hY) (fun y hy => hLeft y (hs hy)) HT HS w hdEq hA hg j
  have E := graphFlux_stack_balance
    (fun i => hor4 (height i) (height (i+1)) (height i))
    (fun i => hor4 (height i) (height (i+1)) (height (i+1)))
    (fun i => vert (height i) (height (i+1))-mass (height i) (height (i+1))) n
    (fun i hi => by
      change hor4 (height i) (height (i+1)) (height i) -
        hor4 (height i) (height (i+1)) (height (i+1)) +
        (vert (height i) (height (i+1)) - mass (height i) (height (i+1))) = 0
      rw [hEach i hi]
      abel) hJoin
  rw [Finset.sum_sub_distrib] at E
  linear_combination -E

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_middle_four_pane_finite_stack_flux
