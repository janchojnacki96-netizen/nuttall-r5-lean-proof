import Nuttall.DeficitICauchyActualRefinedDiagonalFamily
import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitINativeMiddleOpenedLipNormalBanks

/-! The four OPEN middle panes used by the physical B face atlas,
at a fixed regular trimmed slab. A true native central-lip normal
probe enters the indicated pane, with exactly C's region label.
No global selector, residue identity or representation is asserted. -/

noncomputable section

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

namespace Nuttall.DeficitI

/-- Here `right` refers to the physical side of the cut, and
`inner` to being between the lip and the cut. -/
def d8ActualCentralMiddleOpenPane (χ : ℝ → ℝ) (ρ α β frameL frameR : ℝ)
    (right inner : Bool) : Set ℂ :=
  {z | z.im ∈ Ioo α β ∧
    if right then
      if inner then z.re ∈ Ioo (χ z.im) (χ z.im+ρ)
      else z.re ∈ Ioo (χ z.im+ρ) frameR
    else
      if inner then z.re ∈ Ioo (χ z.im-ρ) (χ z.im)
      else z.re ∈ Ioo frameL (χ z.im-ρ)}

theorem d8ActualCentralMiddleOpenPane_label
    {χ : ℝ → ℝ} {ρ α β frameL frameR : ℝ} (hρ : 0 < ρ)
    {right inner : Bool} {z : ℂ}
    (hz : z ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR right inner) :
    openedGraphLipRegion (fun y => χ y-ρ) (fun y => χ y+ρ) χ z =
      (if inner then some (!right) else none) := by
  cases right <;> cases inner
  · have h : z.re < χ z.im-ρ := (show z.re ∈ Ioo frameL (χ z.im-ρ) from hz.2).2
    simp [openedGraphLipRegion,h]
  · have h : z.re ∈ Ioo (χ z.im-ρ) (χ z.im) := hz.2
    have hr : ¬ χ z.im+ρ < z.re := by linarith only [h.2,hρ]
    simp [openedGraphLipRegion,h.1.not_gt,hr,h.2]
  · have h : χ z.im+ρ < z.re := (show z.re ∈ Ioo (χ z.im+ρ) frameR from hz.2).1
    simp [openedGraphLipRegion,h]
  · have h : z.re ∈ Ioo (χ z.im) (χ z.im+ρ) := hz.2
    have hl : ¬ z.re < χ z.im-ρ := by linarith only [h.1,hρ]
    simp [openedGraphLipRegion,hl,h.2.not_gt,h.1.not_gt]

set_option backward.isDefEq.respectTransparency false in
private theorem d8CentralMiddle_parentDeriv_at_cell
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L o κ m s : ℝ}
    (H : CauchyNativeParentArcCell A γ v L o κ m) (hs : s ∈ Icc 0 m) :
    HasDerivAt γ (v (o+s)) (o+s) := by
  have hD := H.shortData.curveDeriv s hs
  have hBack : HasDerivAt (fun t : ℝ => t-o) 1 (o+s) := (hasDerivAt_id' (o+s)).sub_const o
  have he : s = o+s-o := by ring
  have hc := hD.scomp_of_eq (o+s) hBack he
  have hfun : (fun t : ℝ => γ (o+t)) ∘ (fun t : ℝ => t-o) = γ := by
    funext t
    change γ (o+(t-o)) = γ t
    rw [show o+(t-o)=t by ring]
  rw [hfun,one_smul] at hc
  exact hc

set_option maxHeartbeats 1400000 in
theorem d8NativeCentralMiddleProbe_eventually_same_panes
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M) (circle : Bool → ℝ) (right : Bool)
    {χ : ℝ → ℝ} {ρ α β frameL frameR a b V s χ' : ℝ} (hρ : 0 < ρ)
    (i : Fin (R right (.inr none)).cells.count) :
    let W := R right (.inr none)
    let j : D8StoppedArcIndex E M R := ⟨.inr (right,.inr none),i⟩
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let p := A.point s
    let v := A.tangent s
    let Z (τ t : ℝ) := openedLipPhysicalNormal p v
      ((d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction) j.1)*τ) t
    CauchyPhysicalGraphHeightBudget W.parentPoint (fun y => χ y+sideSign right*ρ)
      W.parentLength a b V →
    s ∈ Ioo 0 W.length →
    HasDerivAt χ χ' p.im → p.im ∈ Ioo α β →
    frameL < χ p.im-ρ → χ p.im+ρ < frameR →
    let choose (τ : ℝ) := if τ=1 then right else !right
    ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        Z τ t ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR right (choose τ) ∧
        openedGraphLipRegion (fun y => χ y-ρ) (fun y => χ y+ρ) χ (Z τ t) =
          (if choose τ then some (!right) else none) := by
  intro W j A p v Z B hs hχ hBand hFrameL hFrameR choose τ hτ
  let o := W.start i
  let g (y : ℝ) := χ y+sideSign right*ρ
  have C : CauchyNativeParentArcCell A W.parentPoint W.parentTangent W.parentLength
      o W.curvature W.length := W.chart i
  have hs' : s ∈ Icc 0 W.length := Ioo_subset_Icc_self hs
  have ha : s ∈ A.support := C.support.symm ▸ hs'
  have hLim := C.boundedParameterInterval
  have hu : o+s ∈ Ioo 0 W.parentLength :=
    ⟨add_pos_of_nonneg_of_pos hLim.1 hs.1, by linarith only [hLim.2,hs.2]⟩
  have hp : p = W.parentPoint (o+s) := C.point ha
  have hv : v = W.parentTangent (o+s) := C.tangent ha
  have hpG : p.re = g p.im := by
    have h := congrArg Complex.re (B.onGraph (o+s) (Ioo_subset_Icc_self hu))
    simpa [hp,g,graphPoint,Complex.mul_re] using h
  have hD : HasDerivAt W.parentPoint (W.parentTangent (o+s)) (o+s) :=
    d8CentralMiddle_parentDeriv_at_cell C hs'
  have hg : HasDerivAt g χ' p.im := hχ.add_const _
  have hg' : HasDerivAt g χ' (W.parentPoint (o+s)).im := hp ▸ hg
  obtain ⟨hUp₀,hTan₀⟩ := B.upward_tangent_ratio hu hD hg'
  have hUp : 0 < v.im := by rw [hv]; exact (div_pos zero_lt_one B.speed_pos).trans_le hUp₀
  have hTan : v.re=χ'*v.im := hv.symm ▸ hTan₀
  obtain ⟨hWest,hEast⟩ := openedLipPhysicalNormal_graphSides hpG hg hTan hUp
  have hZ (σ t : ℝ) : Z σ t = openedLipPhysicalNormal p v σ t := by
    change openedLipPhysicalNormal p v (1*σ) t = openedLipPhysicalNormal p v σ t
    rw [one_mul]
  have hRe (σ : ℝ) : Tendsto (fun t => (Z σ t).re) (𝓝[>] (0:ℝ)) (𝓝 p.re) := by
    simpa only [hZ,Function.comp_def] using
      (Complex.continuous_re.tendsto p).comp (openedLipPhysicalNormal_tendsto p v σ)
  have hIm (σ : ℝ) : Tendsto (fun t => (Z σ t).im) (𝓝[>] (0:ℝ)) (𝓝 p.im) := by
    simpa only [hZ,Function.comp_def] using
      (Complex.continuous_im.tendsto p).comp (openedLipPhysicalNormal_tendsto p v σ)
  have hChi (σ : ℝ) : Tendsto (fun t => χ (Z σ t).im) (𝓝[>] (0:ℝ)) (𝓝 (χ p.im)) :=
    by simpa only [Function.comp_def] using hχ.continuousAt.tendsto.comp (hIm σ)
  have hPFrame : frameL < p.re ∧ p.re < frameR := by
    cases right <;> simp [g,sideSign] at hpG <;>
      constructor <;> linarith only [hpG,hFrameL,hFrameR,hρ]
  have hf (σ : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (Z σ t).im ∈ Ioo α β ∧ frameL < (Z σ t).re ∧ (Z σ t).re < frameR := by
    filter_upwards [(hIm σ).eventually (Ioo_mem_nhds hBand.1 hBand.2),
      (tendsto_const_nhds (x:=frameL)).eventually_lt (hRe σ) hPFrame.1,
      (hRe σ).eventually_lt (tendsto_const_nhds (x:=frameR)) hPFrame.2] with t hY hL hR
    exact ⟨hY,hL,hR⟩
  have hW : ∀ᶠ t in 𝓝[>] (0:ℝ), (Z 1 t).re < g (Z 1 t).im := by
    simpa only [hZ] using hWest
  have hE : ∀ᶠ t in 𝓝[>] (0:ℝ), g (Z (-1) t).im < (Z (-1) t).re := by
    simpa only [hZ] using hEast
  have hPane :
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        Z τ t ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR right (choose τ) := by
    rcases hτ with rfl|rfl
    · cases right
      · filter_upwards [hW,hf 1] with t hw ht
        have hh : (Z 1 t).re < χ (Z 1 t).im-ρ := by
          simpa [g,sideSign,sub_eq_add_neg] using hw
        have hn : choose 1=false := by simp [choose]
        simpa only [hn] using
          (show Z 1 t ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR false false from
            ⟨ht.1,ht.2.1,hh⟩)
      · have hc : χ p.im<p.re := by simp [g,sideSign] at hpG; linarith only [hpG,hρ]
        filter_upwards [hW,hf 1,(hChi 1).eventually_lt (hRe 1) hc] with t hw ht hi
        have hh : (Z 1 t).re < χ (Z 1 t).im+ρ := by simpa [g,sideSign] using hw
        have hn : choose 1=true := by simp [choose]
        simpa only [hn] using
          (show Z 1 t ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR true true from
            ⟨ht.1,hi,hh⟩)
    · cases right
      · have hc : p.re<χ p.im := by simp [g,sideSign] at hpG; linarith only [hpG,hρ]
        filter_upwards [hE,hf (-1),(hRe (-1)).eventually_lt (hChi (-1)) hc] with t he ht hi
        have hh : χ (Z (-1) t).im-ρ < (Z (-1) t).re := by
          simpa [g,sideSign,sub_eq_add_neg] using he
        have hn : choose (-1)=true := by norm_num [choose]
        simpa only [hn] using
          (show Z (-1) t ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR false true from
            ⟨ht.1,hh,hi⟩)
      · filter_upwards [hE,hf (-1)] with t he ht
        have hh : χ (Z (-1) t).im+ρ < (Z (-1) t).re := by
          simpa [g,sideSign] using he
        have hn : choose (-1)=false := by norm_num [choose]
        simpa only [hn] using
          (show Z (-1) t ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR true false from
            ⟨ht.1,hh,ht.2.2⟩)
  exact hPane.mono fun _ ht => ⟨ht,d8ActualCentralMiddleOpenPane_label hρ ht⟩

end Nuttall.DeficitI
