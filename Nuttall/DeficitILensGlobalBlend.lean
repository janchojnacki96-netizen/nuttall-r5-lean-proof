import Nuttall.DeficitILensEuclideanSeparation

/-!
Physical C² splice on a common height patch. The height may be read in
the inward orientation, so the same construction applies at either tip.
The result is geometric and makes no assumption about the exponential
weight outside the already certified physical strip.
-/

namespace Nuttall.DeficitI.LensGlobalBlend

open Set Filter
open scoped Topology ContDiff
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEuclideanSeparation

noncomputable section

/-- Blend the actual endpoint graph x into the translated central
graph, using the existing convex blend on physical displacements. -/
def physicalBlend (a w ρ : ℝ) (right : Bool) (χ x : ℝ → ℝ) (y : ℝ) : ℝ :=
  χ y + horizontalBlend a w ρ right (fun z => x z - χ z) y

theorem physicalBlend_convex (a w ρ : ℝ) (right : Bool) (χ x : ℝ → ℝ) (y : ℝ) :
    physicalBlend a w ρ right χ x y =
      (1-overlapCutoff a w y)*x y + overlapCutoff a w y*(χ y+sideSign right*ρ) := by
  unfold physicalBlend horizontalBlend
  ring

def overlapCutoffD (a w y : ℝ) : ℝ := lensCutoffD w 1 (y-a+w)
def overlapCutoffDD (a w y : ℝ) : ℝ := lensCutoffDD w 1 (y-a+w)

theorem overlapCutoff_jet (a w y : ℝ) (hw : 0 < w) :
    HasDerivAt (overlapCutoff a w) (overlapCutoffD a w y) y ∧
    HasDerivAt (overlapCutoffD a w) (overlapCutoffDD a w y) y := by
  have H := ((hasDerivAt_id' y).sub_const a).add_const w
  constructor
  · change HasDerivAt (fun z : ℝ => lensCutoff w 1 (z-a+w)) _ y
    have H' := (lensCutoff_hasDerivAt w 1 (y-a+w)).comp y H
    simpa only [overlapCutoff,overlapCutoffD,Function.comp_def,mul_one] using H'
  · change HasDerivAt (fun z : ℝ => lensCutoffD w 1 (z-a+w)) _ y
    have H' := (lensCutoffD_hasDerivAt w 1 (y-a+w) (by simpa using hw)).comp y H
    simpa only [overlapCutoffD,overlapCutoffDD,Function.comp_def,mul_one] using H'

theorem overlapCutoff_left_jet (a w y : ℝ) (hw : 0 < w) (hy : y ≤ a) :
    overlapCutoff a w y = 0 ∧ overlapCutoffD a w y = 0 ∧ overlapCutoffDD a w y = 0 :=
  lensCutoff_left w 1 (y-a+w) (by simpa using hw) (by linarith)

theorem overlapCutoff_right_jet (a w y : ℝ) (hw : 0 < w) (hy : a+w ≤ y) :
    overlapCutoff a w y = 1 ∧ overlapCutoffD a w y = 0 ∧ overlapCutoffDD a w y = 0 :=
  lensCutoff_right w 1 (y-a+w) (by simpa using hw) (by simp only [one_mul]; linarith)

def physicalBlendD (a w ρ : ℝ) (right : Bool) (χ x χD xD : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1-overlapCutoff a w y)*xD y + overlapCutoff a w y*χD y +
    overlapCutoffD a w y*(χ y+sideSign right*ρ-x y)

def physicalBlendDD (a w ρ : ℝ) (right : Bool)
    (χ x χD xD χDD xDD : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1-overlapCutoff a w y)*xDD y + overlapCutoff a w y*χDD y +
    2*overlapCutoffD a w y*(χD y-xD y) +
    overlapCutoffDD a w y*(χ y+sideSign right*ρ-x y)

/-- Exact first and second derivatives in the physical-height
coordinate; all derivative terms from the cutoff are included. -/
theorem physicalBlend_jet
    {a w ρ y : ℝ} {χ x χD xD χDD xDD : ℝ → ℝ} (right : Bool) (hw : 0 < w)
    (hχ : HasDerivAt χ (χD y) y) (hx : HasDerivAt x (xD y) y)
    (hχD : HasDerivAt χD (χDD y) y) (hxD : HasDerivAt xD (xDD y) y) :
    HasDerivAt (physicalBlend a w ρ right χ x) (physicalBlendD a w ρ right χ x χD xD y) y ∧
    HasDerivAt (physicalBlendD a w ρ right χ x χD xD)
      (physicalBlendDD a w ρ right χ x χD xD χDD xDD y) y := by
  obtain ⟨ht,htD⟩ := overlapCutoff_jet a w y hw
  have hOne := (hasDerivAt_const y (1:ℝ)).sub ht
  have hCentral := hχ.add_const (sideSign right * ρ)
  have he : physicalBlend a w ρ right χ x =
      fun t => (1-overlapCutoff a w t)*x t + overlapCutoff a w t*(χ t+sideSign right*ρ) :=
    funext (physicalBlend_convex a w ρ right χ x)
  constructor
  · rw [he]
    convert (hOne.mul hx).add (ht.mul hCentral) using 1
    simp only [physicalBlendD,Pi.sub_apply]
    ring
  · convert ((hOne.mul hxD).add (ht.mul hχD)).add (htD.mul (hCentral.sub hx)) using 1
    · funext z
      simp only [physicalBlendD,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    · simp only [physicalBlendDD,Pi.sub_apply]
      ring

/-- Matching of the full order-two prescribed jets, including the first
point where the cutoff departs from its constant value. -/
theorem physicalBlend_left_prescribed_jet
    (a w ρ y : ℝ) (right : Bool) (χ x χD xD χDD xDD : ℝ → ℝ)
    (hw : 0 < w) (hy : y ≤ a) :
    physicalBlend a w ρ right χ x y = x y ∧
    physicalBlendD a w ρ right χ x χD xD y = xD y ∧
    physicalBlendDD a w ρ right χ x χD xD χDD xDD y = xDD y := by
  obtain ⟨ht,htD,htDD⟩ := overlapCutoff_left_jet a w y hw hy
  rw [physicalBlend_convex]
  simp [physicalBlendD,physicalBlendDD,ht,htD,htDD]

theorem physicalBlend_right_prescribed_jet
    (a w ρ y : ℝ) (right : Bool) (χ x χD xD χDD xDD : ℝ → ℝ)
    (hw : 0 < w) (hy : a+w ≤ y) :
    physicalBlend a w ρ right χ x y = χ y+sideSign right*ρ ∧
    physicalBlendD a w ρ right χ x χD xD y = χD y ∧
    physicalBlendDD a w ρ right χ x χD xD χDD xDD y = χDD y := by
  obtain ⟨ht,htD,htDD⟩ := overlapCutoff_right_jet a w y hw hy
  rw [physicalBlend_convex]
  simp [physicalBlendD,physicalBlendDD,ht,htD,htDD]

theorem physicalBlend_contDiffAt
    {a w ρ y : ℝ} {χ x : ℝ → ℝ} (right : Bool)
    (hχ : ContDiffAt ℝ 2 χ y) (hx : ContDiffAt ℝ 2 x y) :
    ContDiffAt ℝ 2 (physicalBlend a w ρ right χ x) y := by
  have ht := (overlapCutoff_contDiff a w).contDiffAt (x:=y)
  have hc : ContDiffAt ℝ 2 (fun z => χ z+sideSign right*ρ) y := hχ.add contDiffAt_const
  have he : physicalBlend a w ρ right χ x =
      fun t => (1-overlapCutoff a w t)*x t + overlapCutoff a w t*(χ t+sideSign right*ρ) :=
    funext (physicalBlend_convex a w ρ right χ x)
  rw [he]
  exact ((contDiffAt_const.sub ht).mul hx).add (ht.mul hc)

/-- Seam cuts are chosen in the constant-cutoff guard bands. Values
outside the overlap come from the original endpoint/central graph. -/
def joinedPhysical (l r a w ρ : ℝ) (right : Bool) (χ x : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ l then x y
  else if r ≤ y then χ y+sideSign right*ρ
  else physicalBlend a w ρ right χ x y

theorem joinedPhysical_eq_left
    {l r a w ρ y : ℝ} {χ x : ℝ → ℝ} (right : Bool)
    (hw : 0 < w) (har : a<r) (hy : y≤a) :
    joinedPhysical l r a w ρ right χ x y = x y := by
  by_cases H : y ≤ l
  · simp [joinedPhysical,H]
  · have Hr : ¬ r ≤ y := not_le.mpr (hy.trans_lt har)
    simp [joinedPhysical,H,Hr,physicalBlend_convex, overlapCutoff_left a w y hw hy]

theorem joinedPhysical_eq_right
    {l r a w ρ y : ℝ} {χ x : ℝ → ℝ} (right : Bool)
    (hw : 0 < w) (hla : l<a) (hy : a+w≤y) :
    joinedPhysical l r a w ρ right χ x y = χ y+sideSign right*ρ := by
  have Hl : ¬ y ≤ l := by
    apply not_le.mpr
    linarith only [hla,hy,hw]
  by_cases H : r ≤ y
  · simp [joinedPhysical,Hl,H]
  · simp [joinedPhysical,Hl,H,physicalBlend_convex,overlapCutoff_right a w y hw hy]

/-- The guarded splices agree with the adjoining functions on full
ambient neighborhoods, not only to order two at a point. -/
theorem joinedPhysical_eventuallyEq_joins
    {l r a w ρ : ℝ} {χ x : ℝ → ℝ}
    (right : Bool) (hw : 0 < w) (hla : l<a) (har : a+w<r) :
    (joinedPhysical l r a w ρ right χ x =ᶠ[𝓝 l] x) ∧
    (joinedPhysical l r a w ρ right χ x =ᶠ[𝓝 r] fun y => χ y+sideSign right*ρ) := by
  constructor
  · filter_upwards [Iio_mem_nhds hla] with y hy
    exact joinedPhysical_eq_left right hw (by linarith only [har,hw]) hy.le
  · filter_upwards [Ioi_mem_nhds har] with y hy
    exact joinedPhysical_eq_right right hw hla hy.le

theorem joinedPhysical_exact_joins
    {l r a w ρ : ℝ} {χ x : ℝ → ℝ}
    (right : Bool) (hw : 0 < w) (hla : l<a) (har : a+w<r) :
    let f := joinedPhysical l r a w ρ right χ x
    let g := fun y => χ y+sideSign right*ρ
    (f l = x l ∧ deriv f l = deriv x l ∧ deriv (deriv f) l = deriv (deriv x) l) ∧
    (f r = g r ∧ deriv f r = deriv g r ∧ deriv (deriv f) r = deriv (deriv g) r) := by
  obtain ⟨hL,hR⟩ := joinedPhysical_eventuallyEq_joins (ρ:=ρ) (χ:=χ) (x:=x) right hw hla har
  exact ⟨⟨hL.eq_of_nhds,hL.deriv_eq,hL.deriv.deriv_eq⟩,
    ⟨hR.eq_of_nhds,hR.deriv_eq,hR.deriv.deriv_eq⟩⟩

/-- Ambient C² at every height in the stated patch. Outside the open
overlap only the regularity of the piece actually used is required. -/
theorem joinedPhysical_contDiffOn
    {l r a w ρ : ℝ} {χ x : ℝ → ℝ} (Y : Set ℝ)
    (right : Bool) (hw : 0 < w) (hla : l<a) (har : a+w<r)
    (he : ∀ y ∈ Y, y≤l → ContDiffAt ℝ 2 x y)
    (hb : ∀ y ∈ Y, y∈Ioo l r → ContDiffAt ℝ 2 χ y ∧ ContDiffAt ℝ 2 x y)
    (hc : ∀ y ∈ Y, r≤y → ContDiffAt ℝ 2 χ y) :
    ContDiffOn ℝ 2 (joinedPhysical l r a w ρ right χ x) Y := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  by_cases hl : y≤l
  · have hn : joinedPhysical l r a w ρ right χ x =ᶠ[𝓝 y] x := by
      filter_upwards [Iio_mem_nhds (hl.trans_lt hla)] with z hz
      exact joinedPhysical_eq_left right hw (by linarith only [har,hw]) hz.le
    exact (he y hy hl).congr_of_eventuallyEq hn
  · by_cases hr : r≤y
    · have hn : joinedPhysical l r a w ρ right χ x =ᶠ[𝓝 y] fun z => χ z+sideSign right*ρ := by
        filter_upwards [Ioi_mem_nhds (har.trans_le hr)] with z hz
        exact joinedPhysical_eq_right right hw hla hz.le
      exact ((hc y hy hr).add contDiffAt_const).congr_of_eventuallyEq hn
    · obtain ⟨hχ,hx⟩ := hb y hy ⟨lt_of_not_ge hl,lt_of_not_ge hr⟩
      have hn : joinedPhysical l r a w ρ right χ x =ᶠ[𝓝 y] physicalBlend a w ρ right χ x := by
        filter_upwards [Ioo_mem_nhds (lt_of_not_ge hl) (lt_of_not_ge hr)] with z hz
        simp [joinedPhysical,not_le_of_gt hz.1,not_le_of_gt hz.2]
      exact (physicalBlend_contDiffAt right hχ hx).congr_of_eventuallyEq hn

/-- Both signs retain the same positive horizontal gap. The only input
on endpoint curves is their signed displacement from the same base. -/
theorem physicalBlend_horizontal_gap
    {a w ρ s y : ℝ} {χ xPlus xMinus : ℝ → ℝ} (hw : 0 < w)
    (hPlus : s≤xPlus y-χ y) (hMinus : s≤χ y-xMinus y) :
    2*min s ρ ≤ physicalBlend a w ρ true χ xPlus y-physicalBlend a w ρ false χ xMinus y := by
  have hp := (horizontalBlend_bounds a w ρ s (sideSign true*(xPlus y-χ y)) true
    (fun z => xPlus z-χ z) y hw (by simpa [sideSign] using hPlus) le_rfl).1
  have hm := (horizontalBlend_bounds a w ρ s (sideSign false*(xMinus y-χ y)) false
    (fun z => xMinus z-χ z) y hw (by simp [sideSign]; linarith only [hMinus]) le_rfl).1
  simp only [sideSign,ite_true,ite_false,Bool.false_eq_true,one_mul,neg_one_mul] at hp hm
  unfold physicalBlend
  linarith only [hp,hm]

theorem joinedPhysical_horizontal_gap
    {l r a w ρ s y : ℝ} {χ xPlus xMinus : ℝ → ℝ} (hw : 0 < w)
    (hPlus : y<r ∨ y≤l → s≤xPlus y-χ y) (hMinus : y<r ∨ y≤l → s≤χ y-xMinus y) :
    2*min s ρ ≤ joinedPhysical l r a w ρ true χ xPlus y-
      joinedPhysical l r a w ρ false χ xMinus y := by
  by_cases hl : y≤l
  · simp only [joinedPhysical,hl,ite_true]
    linarith only [hPlus (.inr hl),hMinus (.inr hl),min_le_left s ρ]
  · by_cases hr : r≤y
    · simp [joinedPhysical,hl,hr,sideSign]
      linarith only [min_le_right s ρ]
    · simpa only [joinedPhysical,hl,hr,ite_false] using
        physicalBlend_horizontal_gap (a:=a) (ρ:=ρ) hw
          (hPlus (.inl (lt_of_not_ge hr))) (hMinus (.inl (lt_of_not_ge hr)))

/-- The known Euclidean separation transports unchanged to the guarded
splice, with the Lipschitz bound supplied for just one physical edge. -/
theorem joinedPhysical_euclidean_gap
    {l r a w ρ s A y z : ℝ} {Y : Set ℝ} {χ xPlus xMinus : ℝ → ℝ}
    (hw : 0 < w) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hPlus : ∀ t ∈ Y, t<r ∨ t≤l → s≤xPlus t-χ t)
    (hMinus : ∀ t ∈ Y, t<r ∨ t≤l → s≤χ t-xMinus t)
    (hLip : ∀ t ∈ Y, ∀ u ∈ Y,
      |joinedPhysical l r a w ρ false χ xMinus t-joinedPhysical l r a w ρ false χ xMinus u| ≤
        A*|t-u|)
    (hy : y ∈ Y) (hz : z ∈ Y) :
    (2*min s ρ) / Real.sqrt (1+A^2) ≤ dist
      (graphPoint (joinedPhysical l r a w ρ true χ xPlus) y)
      (graphPoint (joinedPhysical l r a w ρ false χ xMinus) z) :=
  graph_distance_lower (by positivity) hA
    (fun t ht => joinedPhysical_horizontal_gap hw (hPlus t ht) (hMinus t ht)) hLip hy hz

end
end Nuttall.DeficitI.LensGlobalBlend

#print axioms Nuttall.DeficitI.LensGlobalBlend.physicalBlend_jet
#print axioms Nuttall.DeficitI.LensGlobalBlend.physicalBlend_left_prescribed_jet
#print axioms Nuttall.DeficitI.LensGlobalBlend.physicalBlend_right_prescribed_jet
#print axioms Nuttall.DeficitI.LensGlobalBlend.joinedPhysical_exact_joins
#print axioms Nuttall.DeficitI.LensGlobalBlend.joinedPhysical_contDiffOn
#print axioms Nuttall.DeficitI.LensGlobalBlend.joinedPhysical_euclidean_gap
