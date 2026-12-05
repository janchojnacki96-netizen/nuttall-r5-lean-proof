import Nuttall.MomentXiUpperZeroTags
import Nuttall.MomentLocallyFiniteEnumeration
import Nuttall.MomentRadiusDensityFromHeight
import Mathlib.Order.Prod.Lex.Basic

namespace Nuttall

open Complex Set Filter
open Prod.Lex

abbrev RiemannUpperZeroTag := {p : ℂ×ℕ // p∈riemannUpperStripZeroTags}

def riemannUpperTagHeight (p : RiemannUpperZeroTag) : ℝ := p.val.1.im

noncomputable def riemannUpperTagRadius (p : RiemannUpperZeroTag) : ℝ :=
  Real.sqrt ((p.val.1.re-1/2)^2 + (p.val.1.im)^2)

theorem riemannUpperTagHeight_le_radius (p : RiemannUpperZeroTag) :
    riemannUpperTagHeight p ≤ riemannUpperTagRadius p := by
  obtain ⟨⟨h0,h1,hi,_⟩,_⟩ := p.property
  have hd : |p.val.1.re-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith only [h0],by linarith only [h1]⟩
  exact (centeredRadius_sandwich hd hi.le).1

private noncomputable def riemannUpperTagKey (p : RiemannUpperZeroTag) :
    ℝ ×ₗ (ℝ ×ₗ (ℝ ×ₗ ℕ)) :=
  toLex (riemannUpperTagRadius p,toLex (p.val.1.re,toLex (p.val.1.im,p.val.2)))

private theorem riemannUpperTagKey_injective : Function.Injective riemannUpperTagKey := by
  intro p q e
  have h₁ := toLex.injective e
  have h₂ := toLex.injective (congrArg Prod.snd h₁)
  have h₃ := toLex.injective (congrArg Prod.snd h₂)
  apply Subtype.ext
  apply Prod.ext
  · exact Complex.ext (congrArg Prod.fst h₂) (congrArg Prod.fst h₃)
  · exact congrArg (fun x : ℝ × ℕ => x.2) h₃

private noncomputable def riemannUpperTagOrder : LinearOrder RiemannUpperZeroTag :=
  LinearOrder.lift' riemannUpperTagKey riemannUpperTagKey_injective

private theorem finite_riemannUpperTag_lowerSections :
    letI := riemannUpperTagOrder
    ∀ x : RiemannUpperZeroTag, (Iic x).Finite := by
  letI := riemannUpperTagOrder
  intro x
  have H := finite_riemannUpperStripZeroTags_below (riemannUpperTagRadius x)
  apply Set.Finite.of_finite_image (f:=Subtype.val) ?_ Subtype.val_injective.injOn
  apply H.subset
  rintro _ ⟨q,hq,rfl⟩
  have hR : riemannUpperTagRadius q ≤ riemannUpperTagRadius x :=
    Prod.Lex.monotone_fst _ _ (show riemannUpperTagKey q ≤ riemannUpperTagKey x from hq)
  exact ⟨q.property,(riemannUpperTagHeight_le_radius q).trans hR⟩

/-- Assuming infinitude of the upper-strip zeros with multiplicity,
enumerate them without omissions in nondecreasing radius order. -/
noncomputable def riemannUpperTagRadiusOrderIso [Infinite RiemannUpperZeroTag] :
    letI := riemannUpperTagOrder
    ℕ ≃o RiemannUpperZeroTag := by
  letI := riemannUpperTagOrder
  exact orderIsoNatOfFiniteLowerSections RiemannUpperZeroTag finite_riemannUpperTag_lowerSections

noncomputable def riemannUpperTagRadiusEnumeration [Infinite RiemannUpperZeroTag] :
    ℕ ≃ RiemannUpperZeroTag :=
  riemannUpperTagRadiusOrderIso.toEquiv

theorem monotone_riemannUpperTagRadiusEnumeration [Infinite RiemannUpperZeroTag] :
    Monotone (riemannUpperTagRadius ∘ riemannUpperTagRadiusEnumeration) := by
  letI := riemannUpperTagOrder
  intro i j hij
  have H := riemannUpperTagRadiusOrderIso.monotone hij
  exact Prod.Lex.monotone_fst _ _
    (show riemannUpperTagKey (riemannUpperTagRadiusEnumeration i) ≤
      riemannUpperTagKey (riemannUpperTagRadiusEnumeration j) from H)

/-- The finite height section as indices in any complete enumeration,
with multiplicity carried by the tags. -/
noncomputable def riemannUpperTagHeightSection (e : ℕ ≃ RiemannUpperZeroTag) (V : ℝ) :
    Finset ℕ := by
  classical
  have H := finite_riemannUpperStripZeroTags_below V
  exact (H.preimage (f:=Subtype.val ∘ e) (Subtype.val_injective.comp e.injective).injOn).toFinset

theorem mem_riemannUpperTagHeightSection (e : ℕ ≃ RiemannUpperZeroTag) (V : ℝ) (i : ℕ) :
    i∈riemannUpperTagHeightSection e V ↔ riemannUpperTagHeight (e i)≤V := by
  classical
  rw [riemannUpperTagHeightSection,Set.Finite.mem_toFinset,Set.mem_preimage]
  exact ⟨fun h => h.2,fun h => ⟨(e i).property,h⟩⟩

/-- A simple zero on the critical line has only one tag. Its ordinate
is therefore injective on the set of simple line tags. -/
def riemannUpperTagSimpleLine (p : RiemannUpperZeroTag) : Prop :=
  p.val.1.re=1/2 ∧ analyticOrderNatAt riemannZeta p.val.1=1

theorem riemannUpperTagRadius_eq_height_of_simpleLine {p : RiemannUpperZeroTag}
    (h : riemannUpperTagSimpleLine p) : riemannUpperTagRadius p=riemannUpperTagHeight p := by
  obtain ⟨⟨_,_,hi,_⟩,_⟩ := p.property
  simp [riemannUpperTagRadius,riemannUpperTagHeight,h.1,Real.sqrt_sq hi.le]

theorem riemannUpperTagHeight_injOn_simpleLine :
    Set.InjOn riemannUpperTagHeight {p | riemannUpperTagSimpleLine p} := by
  intro p hp q hq h
  have hz : p.val.1=q.val.1 := Complex.ext (hp.1.trans hq.1.symm) h
  have hp0 : p.val.2=0 := by
    have H := p.property.2
    rw [hp.2] at H
    omega
  have hq0 : q.val.2=0 := by
    have H := q.property.2
    rw [hq.2] at H
    omega
  exact Subtype.ext (Prod.ext hz (hp0.trans hq0.symm))

#print axioms riemannUpperTagHeightSection
#print axioms riemannUpperTagHeight_injOn_simpleLine
#print axioms monotone_riemannUpperTagRadiusEnumeration

end Nuttall
