import Nuttall.DeficitICauchyActualStoppedHMiddle
import Nuttall.DeficitINativeMiddleOpenedLipNormalBanks
import Nuttall.DeficitICauchyActualNativeRefinementConstructors
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Both ordinary physical normals on the same native stopped middle
cells. The axis-width theorem supplies ambient raw H equality. The
previous signed normal lemma is applied to the genuine parent
arclength and the exact affine cell offset, not to a rebuilt curve. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open LensCommonCollar LensHorizontalOverlap
open scoped Topology

set_option autoImplicit false

private theorem physicalGraphHeightBudget_change_abscissa
    {γ : ℝ→ℂ} {g G : ℝ→ℝ} {L a b V : ℝ}
    (D : CauchyPhysicalGraphHeightBudget γ g L a b V)
    (ha : a≤b) (hG : EqOn G g (Icc a b)) :
    CauchyPhysicalGraphHeightBudget γ G L a b V := by
  have hAt (y : ℝ) (hy : y∈Icc a b) : graphPoint G y=graphPoint g y := by
    simp only [graphPoint,hG hy]
  refine ⟨D.speed_pos, D.left.trans (hAt a ⟨le_rfl,ha⟩).symm,
    D.right.trans (hAt b ⟨ha,le_rfl⟩).symm, D.band, ?_, ?_,
    D.fromLeft,D.fromRight,D.between⟩
  · intro s hs
    exact (D.onGraph s hs).trans (hAt _ (D.band s hs)).symm
  · intro y hy z hz
    simpa only [hAt y hy,hAt z hz] using D.originalChord y hy z hz

private theorem physicalNativeCell_parent_hasDerivAt
    {A : CauchyAnalyticSource} {γ v : ℝ→ℂ} {L offset κ m s : ℝ}
    (D : CauchyNativeParentArcCell A γ v L offset κ m) (hs : s∈Icc 0 m) :
    HasDerivAt γ (v (offset+s)) (offset+s) := by
  let x := offset+s
  have hNat := D.shortData.curveDeriv s hs
  have hAff : HasDerivAt (fun t : ℝ => t-offset) 1 x := (hasDerivAt_id x).sub_const offset
  have hSub : s=x-offset := by dsimp only [x]; ring
  have hCompose : (fun t : ℝ => γ (offset+t)) ∘ (fun t : ℝ => t-offset)=γ := by
    funext t
    change γ (offset+(t-offset))=γ t
    rw [show offset+(t-offset)=t by ring]
  simpa only [hCompose,one_smul] using hNat.scomp_of_eq hAff hSub

set_option maxHeartbeats 2200000 in
theorem d8ActualStoppedH_native_middle_both_normal
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (W : ∀ right j, CauchyPhysicalNativeArcRefinement (N right j))
    (right : Bool) (j : Option Bool) (g : ℝ→ℝ) (lo hi V : ℝ)
    (hρ : ∀ tip, (E tip).ρ=ρ) (hWidth : ρ<d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im≤((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im≤(E true).chart.tip.im) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let L := d8ActualStoppedLensSeam E Q false
    let U := d8ActualStoppedLensSeam E Q true
    let D := W right (.inr j)
    let RR : D8StoppedArcRefinement N := fun bank k => (W bank k).cells
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N RR)
    let raw := d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
    let r (τ : ℝ) : Option Bool :=
      if τ=1 then (if right then some false else none) else (if right then none else some true)
    lo≤hi → L≤lo → hi≤U →
    CauchyPhysicalGraphHeightBudget D.parentPoint g D.parentLength lo hi V →
    EqOn (G right) g (Icc lo hi) →
    (∀ y∈Ioo lo hi, DifferentiableAt ℝ (G right) y) →
    (∀ y∈Ioo lo hi, ContinuousAt (G false) y ∧ ContinuousAt (G true) y ∧
      ContinuousAt χ y ∧ G false y<χ y ∧ χ y<G true y) →
    (∀ z∈(N right (.inr j)).closedSource, ∀ g : Option Bool, ContinuousAt (raw g) z) →
    ∀ (k : Fin (d8StoppedArcParents E N RR (.inr (right,.inr j))).count),
      let A' := A ⟨.inr (right,.inr j),k⟩
      ∀ᵐ s ∂volume.restrict A'.support, ∀ τ : ℝ, τ=1 ∨ τ= -1 →
        Tendsto (fun t : ℝ => d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
          (A'.point s+(((τ*t:ℝ):ℂ)*Complex.I)*A'.tangent s))
          (𝓝[>] (0:ℝ)) (𝓝 (raw (r τ) (A'.point s))) := by
  intro G L U D RR A raw r hLH hL hU hBg hEq hDiff hCont hRaw k A'
  have hCell : CauchyNativeParentArcCell A' D.parentPoint D.parentTangent
      D.parentLength (D.start k) D.curvature D.length := D.chart k
  have hBg' := physicalGraphHeightBudget_change_abscissa hBg hLH hEq
  have hAe : ∀ᵐ s ∂volume.restrict A'.support, s∈Ioo 0 D.length := by
    rw [hCell.support,←(Measure.restrict_congr_set Ioo_ae_eq_Icc :
      (volume : Measure ℝ).restrict (Ioo 0 D.length)=volume.restrict (Icc 0 D.length))]
    exact ae_restrict_mem (μ:=volume) measurableSet_Ioo
  filter_upwards [hAe] with s hs
  intro τ hτ
  have hs₀ := Ioo_subset_Icc_self hs
  have hsA : s∈A'.support := hCell.support.symm ▸ hs₀
  let x := D.start k+s
  let z := D.parentPoint x
  let v := D.parentTangent x
  have hp : A'.point s=z := hCell.point hsA
  have hv : A'.tangent s=v := hCell.tangent hsA
  have hX₀ := hCell.boundedParameterInterval
  have hx : x∈Ioo 0 D.parentLength :=
    ⟨by dsimp only [x]; linarith only [hX₀.1,hs.1],
      by dsimp only [x]; linarith only [hX₀.2,hs.2]⟩
  have hpH : z.im∈Ioo lo hi := by
    have h0 := hBg'.fromLeft x (Ioo_subset_Icc_self hx)
    have h1 := hBg'.fromRight x (Ioo_subset_Icc_self hx)
    have hq₀ : 0 < V*(z.im-lo) := hx.1.trans_le h0
    have hq₁ : 0 < V*(hi-z.im) := (sub_pos.mpr hx.2).trans_le h1
    constructor
    · by_contra! hN
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hBg'.speed_pos.le
        (sub_nonpos.mpr hN))) hq₀
    · by_contra! hN
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hBg'.speed_pos.le
        (sub_nonpos.mpr hN))) hq₁
  have hSeam : z.im∈Ioo L U := ⟨hL.trans_lt hpH.1,hpH.2.trans_le hU⟩
  have hDer : HasDerivAt D.parentPoint v x := physicalNativeCell_parent_hasDerivAt hCell hs₀
  have hzSrc : z∈(N right (.inr j)).closedSource := by
    rw [←D.parentCarrier]
    exact ⟨x,Ioo_subset_Icc_self hx,rfl⟩
  obtain ⟨hcL,hcR,hχ,horder⟩ := hCont z.im hpH
  have hgDiff : HasDerivAt (G right) (deriv (G right) z.im) z.im :=
    (hDiff z.im hpH).hasDerivAt
  have hbG : CauchyPhysicalGraphHeightBudget D.parentPoint
      (if !right then G false else G true) D.parentLength lo hi V := by
    cases right <;> exact hBg'
  have hbD : HasDerivAt (if !right then G false else G true)
      (deriv (G right) z.im) z.im := by
    cases right <;> exact hgDiff
  let probe (t : ℝ) := z+(((τ*t:ℝ):ℂ)*Complex.I)*v
  have hHlim : Tendsto (fun t => raw (openedGraphLipRegion (G false) (G true) χ (probe t)) (probe t))
      (𝓝[>] (0:ℝ)) (𝓝 (raw (r τ) z)) := by
    have H := hbG.openedLipNormal_limit raw (!right) 1 τ (Or.inl rfl) hτ hx hDer hbD
      hcL hcR hχ horder (hRaw z hzSrc _) (hRaw z hzSrc _)
    cases right <;> simpa [probe,r] using H
  have hSame : d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
      =ᶠ[𝓝 z] fun w => raw (openedGraphLipRegion (G false) (G true) χ w) w :=
    d8ActualStoppedH_eventually_eq_middleRaw_of_axis_width E Q F n p a b u h R lam d ε ρ χ c ell
      hρ hWidth hLower hUpper hSeam
  have hPc : Continuous probe := by dsimp only [probe]; fun_prop
  have hP0 : probe 0=z := by simp [probe]
  have hPt : Tendsto probe (𝓝[>] (0:ℝ)) (𝓝 z) := by
    have H : Tendsto probe (𝓝 (0:ℝ)) (𝓝 (probe 0)) := hPc.continuousAt.tendsto
    simpa only [hP0] using H.mono_left nhdsWithin_le_nhds
  have he : (fun t => d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell (probe t))
      =ᶠ[𝓝[>] (0:ℝ)] fun t => raw (openedGraphLipRegion (G false) (G true) χ (probe t)) (probe t) :=
    hPt.eventually hSame
  simpa only [hp,hv,probe] using Tendsto.congr' he.symm hHlim

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_native_middle_both_normal
