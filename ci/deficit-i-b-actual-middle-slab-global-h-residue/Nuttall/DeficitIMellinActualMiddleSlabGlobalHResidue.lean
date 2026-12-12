import Nuttall.DeficitIMellinActualMiddleFourPaneSlabFlux
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound LensCommonCollar LensGlobalBlend LensHorizontalOverlap
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 3100000 in
/-- The target residue on an actual nonreal central four-pane slab
is the single globally selected D9 row, not four local alternatives.
The auxiliary K ordinate is omitted for this receipt, while the two
true lip exclusions follow from membership in the exact native carrier. -/
theorem actual_mellin_middle_slab_flux_eq_global_H_residue
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales) (F : Bool→ℂ→ℂ)
    (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource)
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
    (w : ℂ) (hwY : w.im∈Ioo α β) (hwL : frameL<w.re) (hwR : w.re<frameR)
    (hwK : w.re≠χ w.im)
    (hTip : ∀ tip : Bool, (E tip).chart.tip.im=if tip then b else -b)
    (hRho : ∀ tip : Bool, (E tip).ρ=ρ)
    (hCore :
      ((E false).chart.Z (-(Q.t₀:ℂ))).im+4*d8AxisFixedWidth Q < w.im ∧
      w.im < -((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im-4*d8AxisFixedWidth Q)
    (hCentral : ∀ bank,
      (MM bank (Sum.inr (none : Option Bool))).closedSource =
        graphPoint (fun y => χ y+sideSign bank*ρ) ''
          Icc (((E false).chart.Z (-(Q.t₀:ℂ))).im+4*d8AxisFixedWidth Q)
            (-((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im-4*d8AxisFixedWidth Q))
    (hOff : w∉⋃ j : D8StoppedContourIndex D8StoppedLipParent,
      (d8StoppedContourSource E MM j).closedSource) :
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
      (2*(Real.pi:ℂ)*I)*(d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell w).ofLp j =
        hterm (raw none) gL lipL + hterm AL lipL χ + hterm AR χ lipR +
          hterm (raw none) lipR gR +
        ((frame gR-frame gL) +
          (edge (raw none) lipL-edge (raw (some true)) lipL) +
          (edge (raw (some false)) lipR-edge (raw none) lipR)) := by
  intro ε d ell gL gR lipL lipR strip H hdEq hClear hCal hg j raw AL AR Wt edge frame hterm
  classical
  have hLip (bank : Bool) :
      w.re≠χ w.im+sideSign bank*ρ := by
    intro he
    let ix : D8StoppedContourIndex D8StoppedLipParent :=
      Sum.inr (bank,Sum.inr (none : Option Bool))
    apply hOff
    apply mem_iUnion_of_mem ix
    change w∈(MM bank (Sum.inr (none : Option Bool))).closedSource
    rw [hCentral bank]
    refine ⟨w.im,⟨hCore.1.le,hCore.2.le⟩,?_⟩
    apply Complex.ext
    · simpa only [graphPoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] using he.symm
    · simp [graphPoint,Complex.add_im,Complex.mul_im]
  have hw1 : w.re≠χ w.im-ρ := by simpa [sideSign,sub_eq_add_neg] using hLip false
  have hw3 : w.re≠χ w.im+ρ := by simpa [sideSign] using hLip true
  have hSlab := actual_mellin_middle_four_pane_trimmed_slab_flux
    (R:=R) hq τ hX c hu hh hb hρ hαβ ha hb₂ hDegree hY hIm hLeft hFrameL hFrameR
    hχm hχ₁ hχ₁C hχ₂ HT HS w hwY.1.ne' hwY.2.ne hwL.ne' hw1 hwK hw3 hwR.ne
    hdEq hClear hCal hg j
  change ((if w∈strip gL lipL then (2*(Real.pi:ℂ)*I)*raw none w else 0) +
    (if w∈strip lipL χ then (2*(Real.pi:ℂ)*I)*raw (some true) w else 0) +
    (if w∈strip χ lipR then (2*(Real.pi:ℂ)*I)*raw (some false) w else 0) +
    (if w∈strip lipR gR then (2*(Real.pi:ℂ)*I)*raw none w else 0)) = _ at hSlab
  have hRad : ∀ tip : Bool, (E tip).ρ ≤ ‖w-(E tip).chart.tip‖ := by
    intro tip
    rw [hRho]
    have hy := hY (Ioo_subset_Icc_self hwY)
    have hIm := Complex.abs_im_le_norm (w-(E tip).chart.tip)
    rw [Complex.sub_im,hTip] at hIm
    cases tip
    · simp only [Bool.false_eq_true,if_false] at hIm
      rw [abs_of_pos (by linarith only [hy.1,hρ])] at hIm
      linarith only [hy.1,hIm]
    · simp only [if_true] at hIm
      rw [abs_of_neg (by linarith only [hy.2,hρ])] at hIm
      linarith only [hy.2,hIm]
  have hSeam : w.im∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) := by
    have hW : 0<d8AxisFixedWidth Q := (d8AxisFixedWidth_admissible Q).1
    constructor
    · simp only [d8ActualStoppedLensSeam,Bool.false_eq_true,if_false]
      linarith only [hCore.1,hW]
    · simp only [d8ActualStoppedLensSeam,if_true]
      linarith only [hCore.2,hW]
  have hRails (bank : Bool) : d8ActualStoppedLensMiddleAbscissa E Q ρ χ bank w.im =
      χ w.im+sideSign bank*ρ := by
    unfold d8ActualStoppedLensMiddleAbscissa d8LipMiddleAbscissa
    have hStop : w.im < -(((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im+
        4*d8AxisFixedWidth Q) := by linarith only [hCore.2]
    rw [if_neg (not_le_of_gt hCore.1),if_neg (not_le_of_gt hStop)]
  let lab := d8ActualStoppedOuterLensLabel E Q ρ F χ w
  have hSel : (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell w).ofLp j=raw lab w := by
    rw [d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ c ell hRad]
    rfl
  have hLab : lab = openedGraphLipRegion lipL lipR χ w := by
    change d8ActualStoppedOuterLensLabel E Q ρ F χ w = _
    rw [d8ActualStoppedOuterLensLabel_middle E Q F ρ χ hSeam]
    unfold openedGraphLipRegion
    rw [hRails false,hRails true]
    simp [lipL,lipR,sideSign,sub_eq_add_neg]
  have hwl : lipL w.im<χ w.im := sub_lt_self _ hρ
  have hwr : χ w.im < lipR w.im := lt_add_of_pos_right _ hρ
  have hM {tag : Option Bool} (ht : lab=tag) :
      (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell w).ofLp j=raw tag w :=
    hSel.trans (congrArg (fun r => raw r w) ht)
  by_cases h1 : w.re < lipL w.im
  · have hOne : w∈strip gL lipL := ⟨hwY,hwL,h1⟩
    have hTwo : w∉strip lipL χ := fun h => (not_lt_of_gt h1) h.2.1
    have hThree : w∉strip χ lipR := fun h => (not_lt_of_gt (h1.trans hwl)) h.2.1
    have hFour : w∉strip lipR gR := fun h => (not_lt_of_gt (h1.trans (hwl.trans hwr))) h.2.1
    have hf := hM (tag:=none) (hLab.trans (by simp only [openedGraphLipRegion,if_pos (Or.inl h1)]))
    rw [hf]
    rw [if_pos hOne,if_neg hTwo,if_neg hThree,if_neg hFour] at hSlab
    simpa only [add_zero] using hSlab
  have h1' : lipL w.im<w.re := lt_of_le_of_ne (le_of_not_gt h1) hw1.symm
  by_cases h2 : w.re<χ w.im
  · have hOne : w∉strip gL lipL := fun h => h1 h.2.2
    have hTwo : w∈strip lipL χ := ⟨hwY,h1',h2⟩
    have hThree : w∉strip χ lipR := fun h => (not_lt_of_gt h2) h.2.1
    have hFour : w∉strip lipR gR := fun h => (not_lt_of_gt (h2.trans hwr)) h.2.1
    have hn : ¬ (w.re < lipL w.im ∨ lipR w.im<w.re) :=
      fun h => h.elim h1 (not_lt_of_gt (h2.trans hwr))
    have hf := hM (tag:=some true) (hLab.trans (by simp only [openedGraphLipRegion,if_neg hn,if_pos h2]))
    rw [hf]
    rw [if_neg hOne,if_pos hTwo,if_neg hThree,if_neg hFour] at hSlab
    simpa only [zero_add,add_zero] using hSlab
  have h2' : χ w.im<w.re := lt_of_le_of_ne (le_of_not_gt h2) hwK.symm
  by_cases h3 : w.re < lipR w.im
  · have hOne : w∉strip gL lipL := fun h => h1 h.2.2
    have hTwo : w∉strip lipL χ := fun h => h2 h.2.2
    have hThree : w∈strip χ lipR := ⟨hwY,h2',h3⟩
    have hFour : w∉strip lipR gR := fun h => (not_lt_of_gt h3) h.2.1
    have hn : ¬ (w.re < lipL w.im ∨ lipR w.im<w.re) := fun h => h.elim h1 (not_lt_of_gt h3)
    have hf := hM (tag:=some false) (hLab.trans (by simp only [openedGraphLipRegion,if_neg hn,if_neg h2]))
    rw [hf]
    rw [if_neg hOne,if_neg hTwo,if_pos hThree,if_neg hFour] at hSlab
    simpa only [zero_add,add_zero] using hSlab
  have h3' : lipR w.im<w.re := lt_of_le_of_ne (le_of_not_gt h3) hw3.symm
  have hOne : w∉strip gL lipL := fun h => h1 h.2.2
  have hTwo : w∉strip lipL χ := fun h => h2 h.2.2
  have hThree : w∉strip χ lipR := fun h => h3 h.2.2
  have hFour : w∈strip lipR gR := ⟨hwY,h3',hwR⟩
  have hf := hM (tag:=none) (hLab.trans (by simp only [openedGraphLipRegion,if_pos (Or.inr h3')]))
  rw [hf]
  rw [if_neg hOne,if_neg hTwo,if_neg hThree,if_pos hFour] at hSlab
  simpa only [zero_add,add_zero] using hSlab

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_middle_slab_flux_eq_global_H_residue
