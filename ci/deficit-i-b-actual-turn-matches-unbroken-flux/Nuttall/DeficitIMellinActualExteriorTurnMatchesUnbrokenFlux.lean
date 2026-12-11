import Nuttall.DeficitIMellinActualExteriorRegularTurnSplitFlux

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory Metric HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 1300000 in
/-- At an ordinary exterior turn, the split physical approach and the
opposite unbroken approach have the same full horizontal flux. Both
persistent components of the split approach use the branch of that
unbroken panel; the collapsing middle component may have any of the
literal labels. No matching of unequal fixed labels is assumed. -/
theorem actual_mellin_exterior_regular_turn_matches_unbroken_flux
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ι' : Type*} {l' : Filter ι'} [l'.IsCountablyGenerated]
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w z₀ : ℂ) (r : Option Bool) (σ : ι→ℂ→Option Bool)
    (hw : z₀≠w) (hOff : z₀∉range (physicalMomentPoint a b χ))
    (hUpper : z₀∉closedBall (cartPoint a b) ρ)
    (hLower : z₀∉closedBall (cartPoint a (-b)) ρ)
    {xL cL cR xR y : ι→ℝ} {L₀ R₀ : ℝ} {Q : Set ℂ}
    (hComp : IsCompact Q) (hQw : w∉Q)
    (hQoff : ∀ z∈Q, z∉range (physicalMomentPoint a b χ))
    (hL : Tendsto xL l (𝓝 L₀)) (hcL : Tendsto cL l (𝓝 z₀.re))
    (hcR : Tendsto cR l (𝓝 z₀.re)) (hR : Tendsto xR l (𝓝 R₀))
    (hy : Tendsto y l (𝓝 z₀.im))
    (hPL : ∀ᶠ i in l, ∀ t∈Icc (0:ℝ) 1,
      (xL i:ℂ)+(t:ℂ)*((cL i:ℂ)-(xL i:ℂ))+(y i:ℂ)*I∈Q)
    (hPR : ∀ᶠ i in l, ∀ t∈Icc (0:ℝ) 1,
      (cR i:ℂ)+(t:ℂ)*((xR i:ℂ)-(cR i:ℂ))+(y i:ℂ)*I∈Q)
    (hLz : L₀≤z₀.re) (hzR : z₀.re≤R₀)
    (hLine : ∀ x∈Icc L₀ R₀, (x:ℂ)+(z₀.im:ℂ)*I∈Q)
    {xL' xR' y' : ι'→ℝ}
    (hL' : Tendsto xL' l' (𝓝 L₀)) (hR' : Tendsto xR' l' (𝓝 R₀))
    (hy' : Tendsto y' l' (𝓝 z₀.im))
    (hP' : ∀ᶠ i in l', ∀ t∈Icc (0:ℝ) 1,
      (xL' i:ℂ)+(t:ℂ)*((xR' i:ℂ)-(xL' i:ℂ))+(y' i:ℂ)*I∈Q) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun r z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → 128<d*z₀.re → (∀ z∈Q, 128≤d*z.re) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let U := fun z => H r z j/(z-w)
      let V := fun i z => H (σ i z) z j/(z-w)
      Tendsto (fun i =>
        (graphHorizontal U (y i) (xL i) (cL i) + graphHorizontal (V i) (y i) (cL i) (cR i)) +
          graphHorizontal U (y i) (cR i) (xR i))
        l (𝓝 (graphHorizontal U z₀.im L₀ R₀)) ∧
      Tendsto (fun i => graphHorizontal U (y' i) (xL' i) (xR' i))
        l' (𝓝 (graphHorizontal U z₀.im L₀ R₀)) := by
  intro ε d H hdEq hClearA hClear hQclear hg j U V
  have hFit₀ {v₁ v₂ : ℝ} (h₁ : L₀≤v₁) (h₂ : v₁≤v₂) (h₃ : v₂≤R₀) :
      ∀ t∈Icc (0:ℝ) 1, (v₁:ℂ)+(t:ℂ)*((v₂:ℂ)-(v₁:ℂ))+(z₀.im:ℂ)*I∈Q := by
    intro t ht
    have hs₁ : 0≤t*(v₂-v₁) := mul_nonneg ht.1 (sub_nonneg.mpr h₂)
    have hs₂ : t*(v₂-v₁)≤v₂-v₁ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr h₂)
    have hh₁ : L₀≤v₁+t*(v₂-v₁) := by linarith only [h₁,hs₁]
    have hh₂ : v₁+t*(v₂-v₁)≤R₀ := by linarith only [h₃,hs₂]
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub] using
      hLine (v₁+t*(v₂-v₁)) ⟨hh₁,hh₂⟩
  have hs := actual_mellin_exterior_regular_turn_split_flux_tendsto (R:=R)
    hq τ hX c hu hh hb hρ ha hb₂ hDegree HT HS ell w z₀ r r σ hw hOff hUpper hLower
    hComp hQw hQoff hL hcL hcR hR hy hPL hPR (hFit₀ le_rfl hLz hzR)
    (hFit₀ hLz hzR le_rfl) hdEq hClearA hClear hQclear hg j
  have hWhole := actual_mellin_fixed_label_moving_horizontal_regular_complement
    (R:=R) hq τ hX c hu hh hb hρ ha hb₂ hDegree HT HS ell w r hComp hQw hQoff
    hL' hR' hy' hP' (hFit₀ le_rfl (hLz.trans hzR) le_rfl) hdEq hClearA hQclear hg j
  let Z := fun x : ℝ => (x:ℂ)+(z₀.im:ℂ)*I
  have hZ : Continuous Z := Complex.continuous_ofReal.add continuous_const
  have hZQ : MapsTo Z (Icc L₀ R₀) Q := fun x hx => hLine x hx
  have hHQ : ContinuousOn (fun z => H r z j) Q := by
    intro z hz
    have hχ := HS.graph.graph_cont
    have hEnds := And.intro HS.graph.left_end HS.graph.right_end
    have hRight (s : ℝ) (hs : s∈Ioo (-b) b) : a<χ s := (HS.graph.graph_value s hs).1
    have hCut : z∉curvedCut b χ := by
      intro e
      apply hQoff z hz
      rw [physicalMomentPoint_range_eq hEnds]
      exact Or.inl e
    have hc : ContinuousAt (H r) z :=
      actual_mellin_outer_lip_fixed_label_H_continuousAt hq c τ hX ell r
        hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight hCut (hQoff z hz)
        HT HS hdEq hClearA (hQclear z hz) hg
    exact ((continuous_apply j).continuousAt.comp hc).continuousWithinAt
  have hUQ : ContinuousOn U Q :=
    hHQ.div (continuous_id.continuousOn.sub continuousOn_const) (fun z hz =>
      sub_ne_zero.mpr (fun e => hQw (e ▸ hz)))
  have hInt : ContinuousOn (U ∘ Z) (Icc L₀ R₀) := hUQ.comp hZ.continuousOn hZQ
  have hIL : IntervalIntegrable (U ∘ Z) volume L₀ z₀.re :=
    (hInt.mono (Icc_subset_Icc_right hzR)).intervalIntegrable_of_Icc hLz
  have hIR : IntervalIntegrable (U ∘ Z) volume z₀.re R₀ :=
    (hInt.mono (Icc_subset_Icc_left hLz)).intervalIntegrable_of_Icc hzR
  have hAdd : graphHorizontal U z₀.im L₀ z₀.re + graphHorizontal U z₀.im z₀.re R₀ =
      graphHorizontal U z₀.im L₀ R₀ := by
    unfold graphHorizontal
    exact intervalIntegral.integral_add_adjacent_intervals hIL hIR
  change Tendsto (fun i =>
    (graphHorizontal U (y i) (xL i) (cL i) + graphHorizontal (V i) (y i) (cL i) (cR i)) +
      graphHorizontal U (y i) (cR i) (xR i))
    l (𝓝 (graphHorizontal U z₀.im L₀ z₀.re + graphHorizontal U z₀.im z₀.re R₀)) at hs
  rw [hAdd] at hs
  exact ⟨hs,hWhole⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_exterior_regular_turn_matches_unbroken_flux
