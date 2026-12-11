import Nuttall.DeficitIOpenedLipGraphNormalSides

/-! Exact local side labels of an opened graph lip outside the
endpoint disks. These are the same labels used by the physical
Mellin S rows: none is exterior, some true is the left lens,
and some false is the right lens. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Physical classifier for the open vertical portion between
two graph lips. It is used only off the lips and cut in the
following one-sided limits. -/
def openedGraphLipRegion (left right χ : ℝ→ℝ) (z : ℂ) : Option Bool :=
  if z.re<left z.im ∨ right z.im<z.re then none else
    if z.re<χ z.im then some true else some false

/-- The two actual local regions along the physical upward
normal. The third curve is the same cut, with strict ordering
of the two lips at the actual point's physical height. -/
theorem openedGraphLipRegion_eventually_upward_banks
    {left right χ : ℝ→ℝ} {p v : ℂ} {xp : ℝ} (leftLip : Bool)
    (hAt : p.re=(if leftLip then left else right) p.im)
    (hX : HasDerivAt (if leftLip then left else right) xp p.im)
    (hTan : v.re=xp*v.im) (hUp : 0<v.im)
    (hL : ContinuousAt left p.im) (hR : ContinuousAt right p.im) (hχ : ContinuousAt χ p.im)
    (hOrder : left p.im<χ p.im ∧ χ p.im<right p.im) :
    (∀ᶠ t in 𝓝[>] (0:ℝ),
      openedGraphLipRegion left right χ (openedLipPhysicalNormal p v 1 t)=
        (if leftLip then none else some false)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ),
      openedGraphLipRegion left right χ (openedLipPhysicalNormal p v (-1) t)=
        (if leftLip then some true else none)) := by
  obtain ⟨hw,he⟩ := openedLipPhysicalNormal_graphSides hAt hX hTan hUp
  have hRe (σ : ℝ) :
      Tendsto (fun t => (openedLipPhysicalNormal p v σ t).re) (𝓝[>] (0:ℝ)) (𝓝 p.re) :=
    (Complex.continuous_re.tendsto p).comp (openedLipPhysicalNormal_tendsto p v σ)
  have hIm (σ : ℝ) :
      Tendsto (fun t => (openedLipPhysicalNormal p v σ t).im) (𝓝[>] (0:ℝ)) (𝓝 p.im) :=
    (Complex.continuous_im.tendsto p).comp (openedLipPhysicalNormal_tendsto p v σ)
  have hLeft (σ : ℝ) :
      Tendsto (fun t => left (openedLipPhysicalNormal p v σ t).im) (𝓝[>] (0:ℝ)) (𝓝 (left p.im)) :=
    hL.tendsto.comp (hIm σ)
  have hRight (σ : ℝ) :
      Tendsto (fun t => right (openedLipPhysicalNormal p v σ t).im) (𝓝[>] (0:ℝ)) (𝓝 (right p.im)) :=
    hR.tendsto.comp (hIm σ)
  have hCut (σ : ℝ) :
      Tendsto (fun t => χ (openedLipPhysicalNormal p v σ t).im) (𝓝[>] (0:ℝ)) (𝓝 (χ p.im)) :=
    hχ.tendsto.comp (hIm σ)
  cases leftLip
  · change p.re=right p.im at hAt
    have hNonL : left p.im<p.re := by rw [hAt]; exact hOrder.1.trans hOrder.2
    have hNonC : χ p.im<p.re := by rw [hAt]; exact hOrder.2
    constructor
    · filter_upwards [hw,(hLeft 1).eventually_lt (hRe 1) hNonL,
        (hCut 1).eventually_lt (hRe 1) hNonC] with t hW hLt hCt
      change (openedLipPhysicalNormal p v 1 t).re<right (openedLipPhysicalNormal p v 1 t).im at hW
      simp [openedGraphLipRegion,hLt.not_gt,hW.not_gt,hCt.not_gt]
    · filter_upwards [he] with t hE
      change right (openedLipPhysicalNormal p v (-1) t).im<(openedLipPhysicalNormal p v (-1) t).re at hE
      simp [openedGraphLipRegion,hE]
  · change p.re=left p.im at hAt
    have hNonR : p.re<right p.im := by rw [hAt]; exact hOrder.1.trans hOrder.2
    have hNonC : p.re<χ p.im := by rw [hAt]; exact hOrder.1
    constructor
    · filter_upwards [hw] with t hW
      change (openedLipPhysicalNormal p v 1 t).re<left (openedLipPhysicalNormal p v 1 t).im at hW
      simp [openedGraphLipRegion,hW]
    · filter_upwards [he,(hRe (-1)).eventually_lt (hRight (-1)) hNonR,
        (hRe (-1)).eventually_lt (hCut (-1)) hNonC] with t hE hRt hCt
      change left (openedLipPhysicalNormal p v (-1) t).im<(openedLipPhysicalNormal p v (-1) t).re at hE
      simp [openedGraphLipRegion,hE.not_gt,hRt.not_gt,hCt]

/-- Feed the two fixed-label ordinary germs into the genuine
physical normal. This allows either orientation of the same
native upward chart and does not infer an analytic germ from L². -/
theorem openedGraphLip_normal_limit_of_fixed_label_germs
    {A : Type*} [TopologicalSpace A] (H : Option Bool→ℂ→A)
    {left right χ : ℝ→ℝ} {p v : ℂ} {xp : ℝ}
    (leftLip : Bool) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (hAt : p.re=(if leftLip then left else right) p.im)
    (hX : HasDerivAt (if leftLip then left else right) xp p.im)
    (hTan : v.re=xp*v.im) (hUp : 0<v.im)
    (hL : ContinuousAt left p.im) (hR : ContinuousAt right p.im) (hχ : ContinuousAt χ p.im)
    (hOrder : left p.im<χ p.im ∧ χ p.im<right p.im)
    (hcP : ContinuousAt (H (if leftLip then none else some false)) p)
    (hcM : ContinuousAt (H (if leftLip then some true else none)) p) :
    let r := if σ=1 then (if leftLip then none else some false) else
      (if leftLip then some true else none)
    Tendsto (fun t : ℝ => H (openedGraphLipRegion left right χ (openedLipPhysicalNormal p v σ t))
      (openedLipPhysicalNormal p v σ t)) (𝓝[>] (0:ℝ)) (𝓝 (H r p)) := by
  intro r
  obtain ⟨hw,he⟩ := openedGraphLipRegion_eventually_upward_banks leftLip hAt hX hTan hUp hL hR hχ hOrder
  rcases hσ with hs|hs
  · have HH := hcP.tendsto.comp (openedLipPhysicalNormal_tendsto p v 1)
    have HE : (fun t : ℝ => H (if leftLip then none else some false)
        (openedLipPhysicalNormal p v 1 t)) =ᶠ[𝓝[>] (0:ℝ)]
        (fun t : ℝ => H (openedGraphLipRegion left right χ (openedLipPhysicalNormal p v 1 t))
          (openedLipPhysicalNormal p v 1 t)) := by
      filter_upwards [hw] with t ht
      rw [ht]
    have hp : (1:ℝ)=1 := rfl
    simpa only [r,hs,if_pos hp,if_true] using HH.congr' HE
  · have hNeg : (-1:ℝ)≠1 := by norm_num
    have HH := hcM.tendsto.comp (openedLipPhysicalNormal_tendsto p v (-1))
    have HE : (fun t : ℝ => H (if leftLip then some true else none)
        (openedLipPhysicalNormal p v (-1) t)) =ᶠ[𝓝[>] (0:ℝ)]
        (fun t : ℝ => H (openedGraphLipRegion left right χ (openedLipPhysicalNormal p v (-1) t))
          (openedLipPhysicalNormal p v (-1) t)) := by
      filter_upwards [he] with t ht
      rw [ht]
    simpa only [r,hs,if_neg hNeg] using HH.congr' HE

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.openedGraphLipRegion_eventually_upward_banks
#print axioms Nuttall.DeficitI.openedGraphLip_normal_limit_of_fixed_label_germs
