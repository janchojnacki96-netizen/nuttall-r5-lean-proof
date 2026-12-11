import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic

namespace Nuttall.DeficitI
open Complex Set
open scoped Interval
noncomputable section

/-- A strict monotone-height piece is represented by a single graph
on its exact closed height interval. This retains the physical curve
(including both endpoints), irrespective of native traversal direction.
The inverse map is only used on the genuine height interval. -/
theorem physical_monotone_height_piece_graph
    {a b : ℝ} {γ : ℝ→ℂ}
    (hab : a≤b) (hc : ContinuousOn γ (Icc a b))
    (hm : StrictMonoOn (fun t => (γ t).im) (Icc a b) ∨
      StrictAntiOn (fun t => (γ t).im) (Icc a b)) :
    let T := uIcc (γ a).im (γ b).im
    ∃ inv : ℝ→ℝ,
      ContinuousOn inv T ∧
      (∀ y∈T, inv y∈Icc a b ∧ (γ (inv y)).im=y) ∧
      (∀ t∈Icc a b, (γ t).im∈T ∧ inv (γ t).im=t) ∧
      (γ '' Icc a b = {z : ℂ | z.im∈T ∧ z.re=(γ (inv z.im)).re}) := by
  classical
  intro T
  let J := Icc a b
  let h : ℝ→ℝ := fun t => (γ t).im
  have hC : ContinuousOn h J := Complex.continuous_im.comp_continuousOn hc
  have ha : a∈J := ⟨le_rfl,hab⟩
  have hb : b∈J := ⟨hab,le_rfl⟩
  have hI : h '' J=T := by
    rcases hm with hInc|hDec
    · have hO : h a≤h b := hInc.monotoneOn ha hb hab
      change h '' Icc a b = uIcc (h a) (h b)
      rw [uIcc_of_le hO]
      exact hC.image_Icc_of_monotoneOn hab hInc.monotoneOn
    · have hO : h b≤h a := hDec.antitoneOn ha hb hab
      change h '' Icc a b = uIcc (h a) (h b)
      rw [uIcc_of_ge hO]
      exact hC.image_Icc_of_antitoneOn hab hDec.antitoneOn
  have hInj : InjOn h J := hm.elim (fun h => h.injOn) (fun h => h.injOn)
  let f : J→T := fun t => ⟨h t, hI ▸ mem_image_of_mem h t.property⟩
  have hfI : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact hInj x.property y.property (congrArg Subtype.val h)
  have hfS : Function.Surjective f := by
    intro y
    have hy : (y:ℝ)∈h '' J := hI.symm ▸ y.property
    obtain ⟨x,hx,hxy⟩ := hy
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  let ef : J ≃ T := Equiv.ofBijective f ⟨hfI,hfS⟩
  have hfC : Continuous f := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_restrict.mp hC
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let home : J ≃ₜ T := Continuous.homeoOfEquivCompactToT2 (f:=ef) hfC
  let inv : ℝ→ℝ := fun y => if hy : y∈T then (home.symm ⟨y,hy⟩ : ℝ) else a
  have hInv (y : ℝ) (hy : y∈T) : inv y=(home.symm ⟨y,hy⟩ : ℝ) := by
    dsimp only [inv]
    rw [dif_pos hy]
  have hR (y : ℝ) (hy : y∈T) : inv y∈J ∧ h (inv y)=y := by
    rw [hInv y hy]
    refine ⟨(home.symm ⟨y,hy⟩).property,?_⟩
    exact congrArg Subtype.val (home.apply_symm_apply ⟨y,hy⟩)
  have hL (t : ℝ) (ht : t∈J) : h t∈T ∧ inv (h t)=t := by
    have hT : h t∈T := (f ⟨t,ht⟩).property
    refine ⟨hT,?_⟩
    rw [hInv _ hT]
    exact congrArg Subtype.val (home.symm_apply_apply ⟨t,ht⟩)
  refine ⟨inv,?_,hR,hL,?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have He : (fun y : T => inv y) = fun y : T => (home.symm y : ℝ) := by
      funext y
      exact hInv y y.property
    change Continuous (fun y : T => inv y)
    rw [He]
    exact continuous_subtype_val.comp home.symm.continuous
  · ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      have ht' := hL t ht
      change h t∈T ∧ (γ t).re=(γ (inv (h t))).re
      rw [ht'.2]
      exact ⟨ht'.1,rfl⟩
    · intro hz
      have h := hR z.im hz.1
      exact ⟨inv z.im,h.1,Complex.ext hz.2.symm h.2⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_monotone_height_piece_graph
