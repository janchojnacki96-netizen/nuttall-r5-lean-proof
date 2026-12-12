import Nuttall.DeficitIActualTurnFixedHorizontalClipCommonGuardedBanks
import Nuttall.DeficitIMellinActualTurnSelectedHorizontalCommonFlux

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation TruncatedDeformation CurvedRoot OuterLog HomogeneousRow
open PhysicalCutClearance SzegoLocalTubeBound MeasureTheory
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 5000000 in
/-- At a genuine clipped strict maximum, both literal chart-selected
horizontal fluxes have a common limit. The source, radius and labels
are proved on one common physical clip, not assumed as slice data. -/
theorem PhysicalEndpointInverseCertificate.actual_turn_selected_horizontal_flux_admissible_at_strict_max
    {q : LensCommonCollar.Scales} {A : ℂ} {L F₁ F₂ : ℂ→ℂ}
    {ρ dlo dhi ℓ t₀ r : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (tipUpper right : Bool)
    (CD : LensCommonCollar.Chart q A (fun z => L (z-A)) F₁ F₂ D.Z D.Z₁ (if tipUpper then 1 else -1))
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (hdlo : 0<dlo) (hdhi : 0<dhi)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) q.R))
    (ht₀ : t₀∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)))
    (hRange : Icc ℓ r ⊆ Icc (q.C₁*ρ) (2*(q.C₁*ρ))) (hlt : ℓ<t₀) (htr : t₀<r)
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    (hLiteral : (M (.inl (tipUpper,false))).closedSource =
      D.Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    {δ a b u h R₀ lam dTube δTube Kmax Mtube Xr Lt ηt B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hδ : 0<δ) {n p : ℕ} (hn : 0<n) (t : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t)) (coef : Fin p→ℂ)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (n:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δTube Kmax dTube ρ Mtube 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lt ηt B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w : ℂ) :
    let T := D.nativeTurnFrame ρ q.c₁ q.C₁ tipUpper right
    let P := T.rawPoint
    let X := fun t : ℝ => (P t).re
    let Y := fun t : ℝ => (P t).im
    let z₀ := P t₀
    let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hX)⁻¹
    let d := 4*(n:ℝ)*ε
    let label := fun z => endpointTwoLipAngularRegion tipUpper (lensTurnAngleAtSq ρ q.c₁ q.C₁) (L (z-A))
    let raw := fun tag z => physicalMellinLensRow tag n p a b u h R₀ lam d ε χ coef ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    deriv Y t₀=0 → z₀∈ball A q.R →
    z₀∉range (physicalMomentPoint a b χ) → z₀≠w → 128<d*z₀.re →
    z₀∉closedBall (cartPoint a b) ρ → z₀∉closedBall (cartPoint a (-b)) ρ →
    (∀ z∈closedBall z₀ δ, z∈(M (.inl (tipUpper,false))).closedSource → z∈P '' Ioo ℓ r) →
    (∀ z∈closedBall z₀ δ, z₀.im<z.im → z∉(M (.inl (tipUpper,false))).closedSource) →
    StrictMonoOn Y (Icc ℓ t₀) → StrictAntiOn Y (Icc t₀ r) →
    (StrictMonoOn X (Icc ℓ r) ∨ StrictAntiOn X (Icc ℓ r)) →
    dTube=d → 128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef) (scaledMellinWeight n t d)) →
    ∃ c>0, ∃ tag : Option Bool,
      ∀ j : Fin 2,
      let S := fun z => raw (label z) z j/(z-w)
      let U := fun z => raw tag z j/(z-w)
      let f := fun y => graphHorizontal S y (z₀.re-c) (z₀.re+c)
      let lim := graphHorizontal U z₀.im (z₀.re-c) (z₀.re+c)
      Tendsto f (𝓝[<] z₀.im) (𝓝 lim) ∧ Tendsto f (𝓝[>] z₀.im) (𝓝 lim) := by
  intro T P X Y z₀ ε d label raw hStat hWin hOff hPole hClear hUp hLo
    hLocal hAbove hInc hDec hRe hdEq hBase hInt
  have hGraph := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  obtain ⟨sgn,_,_,_,e,he,c,hc,hGuard,hUpperLabel,hBox,hSamples⟩ :=
    D.actual_turn_fixed_horizontal_clip_common_guarded_banks tipUpper right CD
      hρ hsmall hCap hdlo hdhi hF ht₀ hRange hlt htr M hLiteral (d:=d)
      hδ hGraph hEnds w hStat hWin hOff hPole hClear hLocal hAbove hInc hDec hRe
  let tag : Option Bool := if sgn=1 then (if right then some false else none)
    else (if right then none else some true)
  let xL := z₀.re-c
  let xR := z₀.re+c
  let Q := closedBall z₀ e
  have hLR : xL ≤ xR := by dsimp only [xL,xR]; linarith only [hc]
  have hHalf : 0<e/4 := div_pos he.1 (by norm_num)
  have hLow : z₀.im-e/4<z₀.im := by linarith only [hHalf]
  have hHigh : z₀.im<z₀.im+e/4 := by linarith only [hHalf]
  have ELo : ∀ᶠ y in 𝓝[<] z₀.im, y∈Icc (z₀.im-e/4) (z₀.im+e/4) :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hLow hHigh)
  have EHi : ∀ᶠ y in 𝓝[>] z₀.im, y∈Ioo z₀.im (z₀.im+e/4) := by
    have hE : Iio (z₀.im+e/4) ∈ 𝓝[>] z₀.im :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hHigh)
    filter_upwards [self_mem_nhdsWithin,hE] with y hy hy'
    exact ⟨hy,hy'⟩
  obtain ⟨l,k,hRoots,hl,hk,_⟩ :=
    actual_physical_turn_strict_max_clipped_root_limits CD (endpointLensUpper tipUpper right)
      hρ hsmall hCap hRange hlt htr hInc hDec
  have hYLo : max (Y ℓ) (Y r)<Y t₀ := max_lt
    (hInc ⟨le_rfl,hlt.le⟩ ⟨hlt.le,le_rfl⟩ hlt)
    (hDec ⟨le_rfl,htr.le⟩ ⟨htr.le,le_rfl⟩ htr)
  have EY : ∀ᶠ y in 𝓝[<] z₀.im, y∈Ioo (max (Y ℓ) (Y r)) (Y t₀) := by
    have hE : Ioi (max (Y ℓ) (Y r)) ∈ 𝓝[<] z₀.im :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hYLo)
    filter_upwards [hE,self_mem_nhdsWithin] with y hy hy'
    exact ⟨hy,hy'⟩
  let cL := fun y => min (X (l y)) (X (k y))
  let cR := fun y => max (X (l y)) (X (k y))
  have hl' : Tendsto (fun y => X (l y)) (𝓝[<] z₀.im) (𝓝 z₀.re) := hl
  have hk' : Tendsto (fun y => X (k y)) (𝓝[<] z₀.im) (𝓝 z₀.re) := hk
  have hCL : Tendsto cL (𝓝[<] z₀.im) (𝓝 z₀.re) := by
    simpa only [min_self,cL] using hl'.min hk'
  have hCR : Tendsto cR (𝓝[<] z₀.im) (𝓝 z₀.re) := by
    simpa only [max_self,cR] using hl'.max hk'
  have hClip : ∀ᶠ y in 𝓝[<] z₀.im,
      cL y∈Icc xL xR ∧ cR y∈Icc xL xR ∧
      (∀ x∈Ioo xL (cL y), label ((x:ℂ)+(y:ℂ)*I)=tag) ∧
      (∀ x∈Ioo (cR y) xR, label ((x:ℂ)+(y:ℂ)*I)=tag) := by
    filter_upwards [hSamples,EY] with y hS hy
    obtain ⟨l',hl',k',hk',hl'y,hk'y,_,hl'clip,hk'clip,hLabels⟩ := hS
    obtain ⟨hl₁,hly,hk₁,hky,_⟩ := hRoots y hy
    have eL : l y=l' := hInc.injOn
      (Ioo_subset_Icc_self hl₁) (Ioo_subset_Icc_self hl') (hly.trans hl'y.symm)
    have eR : k y=k' := hDec.injOn
      (Ioo_subset_Icc_self hk₁) (Ioo_subset_Icc_self hk') (hky.trans hk'y.symm)
    have hMin : cL y∈Icc xL xR := by
      change min (X (l y)) (X (k y))∈Icc _ _
      rw [eL,eR]
      exact ⟨le_min hl'clip.1.le hk'clip.1.le,(min_le_left _ _).trans hl'clip.2.le⟩
    have hMax : cR y∈Icc xL xR := by
      change max (X (l y)) (X (k y))∈Icc _ _
      rw [eL,eR]
      exact ⟨hl'clip.1.le.trans (le_max_left _ _),max_le hl'clip.2.le hk'clip.2.le⟩
    refine ⟨hMin,hMax,?_,?_⟩
    · intro x hx
      have h' : x < min (X l') (X k') := by simpa only [cL,eL,eR] using hx.2
      exact hLabels x ⟨hx.1.le,hx.2.le.trans hMin.2⟩ (Or.inl h')
    · intro x hx
      have h' : max (X l') (X k') < x := by simpa only [cR,eL,eR] using hx.1
      exact hLabels x ⟨hMax.1.trans hx.1.le,hx.2.le⟩ (Or.inr h')
  have hInterp {y v₁ v₂ : ℝ} (hy : y∈Icc (z₀.im-e/4) (z₀.im+e/4))
      (h₁ : v₁∈Icc xL xR) (h₂ : v₂∈Icc xL xR) (hOrd : v₁ ≤ v₂) :
      ∀ t∈Icc (0:ℝ) 1, (v₁:ℂ)+(t:ℂ)*((v₂:ℂ)-(v₁:ℂ))+(y:ℂ)*I∈Q := by
    intro k hk
    have h₀ : 0 ≤ k*(v₂-v₁) := mul_nonneg hk.1 (sub_nonneg.mpr hOrd)
    have h₁' : k*(v₂-v₁) ≤ v₂-v₁ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk.2 (sub_nonneg.mpr hOrd)
    have hx₁ : xL ≤ v₁+k*(v₂-v₁) := by linarith only [h₁.1,h₀]
    have hx₂ : v₁+k*(v₂-v₁) ≤ xR := by linarith only [h₂.2,h₁']
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub] using
      ball_subset_closedBall (hBox _ ⟨hx₁,hx₂⟩ y hy)
  have hPL : ∀ᶠ y in 𝓝[<] z₀.im,
      ∀ t∈Icc (0:ℝ) 1, (xL:ℂ)+(t:ℂ)*((cL y:ℂ)-(xL:ℂ))+(y:ℂ)*I∈Q := by
    filter_upwards [ELo,hClip] with y hy hc'
    exact hInterp hy ⟨le_rfl,hLR⟩ hc'.1 hc'.1.1
  have hPR : ∀ᶠ y in 𝓝[<] z₀.im,
      ∀ t∈Icc (0:ℝ) 1, (cR y:ℂ)+(t:ℂ)*((xR:ℂ)-(cR y:ℂ))+(y:ℂ)*I∈Q := by
    filter_upwards [ELo,hClip] with y hy hc'
    exact hInterp hy hc'.2.1 ⟨hLR,le_rfl⟩ hc'.2.1.2
  have hPU : ∀ᶠ (y : ℝ) in 𝓝[>] z₀.im,
      ∀ t∈Icc (0:ℝ) 1, (xL:ℂ)+(t:ℂ)*((xR:ℂ)-(xL:ℂ))+(y:ℂ)*I∈Q := by
    filter_upwards [EHi] with y hy
    exact hInterp ⟨hLow.le.trans hy.1.le,hy.2.le⟩ ⟨le_rfl,hLR⟩ ⟨hLR,le_rfl⟩ hLR
  have hLine : ∀ x∈Icc xL xR, (x:ℂ)+(z₀.im:ℂ)*I∈Q :=
    fun x hx => ball_subset_closedBall (hBox x hx _ ⟨hLow.le,hHigh.le⟩)
  have hConstL : Tendsto (fun _ : ℝ => xL) (𝓝[<] z₀.im) (𝓝 xL) := tendsto_const_nhds
  have hConstR : Tendsto (fun _ : ℝ => xR) (𝓝[<] z₀.im) (𝓝 xR) := tendsto_const_nhds
  have hIdL : Tendsto (fun y : ℝ => y) (𝓝[<] z₀.im) (𝓝 z₀.im) := nhdsWithin_le_nhds
  have hIdR : Tendsto (fun y : ℝ => y) (𝓝[>] z₀.im) (𝓝 z₀.im) := nhdsWithin_le_nhds
  refine ⟨c,hc,tag,?_⟩
  exact actual_mellin_native_turn_selected_horizontal_matches_unbroken
    (R:=R₀) hn t hX coef CD tipUpper right hsmall hu hh hb hρ ha hb₂ hDegree HT HS
    ell w z₀ tag hPole hOff hUp hLo (isCompact_closedBall z₀ e)
    (fun hw => (hGuard w hw).2.2.2.2.1 rfl) (fun z hz => (hGuard z hz).2.2.2.1)
    hConstL hCL hCR hConstR hIdL hPL hPR
    (by dsimp only [xL]; linarith only [hc]) (by dsimp only [xR]; linarith only [hc]) hLine
    tendsto_const_nhds tendsto_const_nhds hIdR hPU hdEq hBase hClear
    (fun z hz => (hGuard z hz).2.2.2.2.2) hInt
    (by
      filter_upwards [ELo,hClip] with y hy hc'
      refine ⟨hc'.1.1,min_le_max,hc'.2.1.2,?_,?_,hc'.2.2.1,hc'.2.2.2⟩
      · intro x hx
        have h := hGuard _ (ball_subset_closedBall (hBox x hx y hy))
        exact ⟨h.1,h.2.1,h.2.2.1⟩
      · intro x hx
        exact (hGuard _ (ball_subset_closedBall (hBox x hx y hy))).2.2.2)
    (by
      filter_upwards [EHi] with y hy
      intro x hx
      exact hUpperLabel x (Ioo_subset_Icc_self hx) y hy)
    (Eventually.of_forall (fun _ => hLR))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_turn_selected_horizontal_flux_admissible_at_strict_max
