import Nuttall.DeficitICauchyPhysicalBandTrueEdgeAdjacency
import Nuttall.DeficitICauchyClosedFaceResidue
import Nuttall.DeficitICauchyClosedFaceNoPole

namespace Nuttall.DeficitI
open Complex Set Filter
open scoped Topology
noncomputable section

def physicalClosedHorizontalStripFace {n : ℕ} (x : Fin (n+1)→ℝ→ℝ)
    (a b : ℝ) (i : Fin n) : Set ℂ :=
  {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (x i.castSucc z.im) (x i.succ z.im)}

def physicalClosedBandFaceWeightedFlux {n : ℕ} (x x₁ : Fin (n+1)→ℝ→ℝ)
    (a b : ℝ) (F : Fin n→ℂ→ℂ) (w : ℂ) (i : Fin n) : ℂ :=
  let f := fun z : ℂ => F i z/(z-w)
  graphHorizontal f a (x i.castSucc a) (x i.succ a) -
    graphHorizontal f b (x i.castSucc b) (x i.succ b) +
    graphUpward f a b (x i.succ) (x₁ i.succ) -
    graphUpward f a b (x i.castSucc) (x₁ i.castSucc)

/-- Actual adjacent trimmed graph faces, with the right graph
positive and the left graph negative in upward parameter. The
row on each closed face can be its appropriate local completed H
branch. This is a per-face finite receipt, before any event-level
excision or vertical bank-change-of-variable limit. -/
theorem physical_closed_height_band_face_weighted_flux
    {n : ℕ} {a b : ℝ} (hab : a≤b)
    (x x₁ x₂ : Fin (n+1)→ℝ→ℝ) (F : Fin n→ℂ→ℂ) (w : ℂ)
    (hD : ∀ e y, y∈Icc a b → HasDerivAt (x e) (x₁ e y) y)
    (hC : ∀ e, ContinuousOn (x₁ e) (Icc a b))
    (hD₂ : ∀ e y, y∈Ioo a b → HasDerivAt (x₁ e) (x₂ e y) y)
    (hOrder : ∀ y∈Icc a b, StrictMono (fun e => x e y))
    (hFclosed : ∀ i, ContinuousOn (F i) (physicalClosedHorizontalStripFace x a b i))
    (hFopen : ∀ i, DifferentiableOn ℂ (F i) (physicalHorizontalStripFace x a b i))
    (htop : w.im≠b) (hbottom : w.im≠a)
    (hEdge : ∀ e, w.re≠x e w.im) :
    ∀ i, (w ∈ physicalHorizontalStripFace x a b i →
        physicalClosedBandFaceWeightedFlux x x₁ a b F w i=(2*(Real.pi:ℂ)*I)*F i w) ∧
      (w ∉ physicalHorizontalStripFace x a b i →
        physicalClosedBandFaceWeightedFlux x x₁ a b F w i=0) := by
  intro i
  let L := x i.castSucc
  let R := x i.succ
  have hLr : i.castSucc < i.succ := by
    change i.val < i.val + 1
    omega
  have hWidth (y : ℝ) (hy : y∈Icc a b) : L y<R y := hOrder y hy hLr
  have hOpen : IsOpen {z : ℂ | z.im ∈ Ioo a b ∧ z.re ∈ Ioo (L z.im) (R z.im)} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hy : z.im∈Icc a b := Ioo_subset_Icc_self hz.1
    have hi : ContinuousAt Complex.im z := Complex.continuous_im.continuousAt
    have hr : ContinuousAt Complex.re z := Complex.continuous_re.continuousAt
    have hLc : ContinuousAt L z.im := (hD i.castSucc z.im hy).continuousAt
    have hRc : ContinuousAt R z.im := (hD i.succ z.im hy).continuousAt
    have hLz : ContinuousAt (L ∘ Complex.im) z := hLc.comp hi
    have hRz : ContinuousAt (R ∘ Complex.im) z := hRc.comp hi
    have hV : ∀ᶠ u : ℂ in 𝓝 z, u.im∈Ioo a b :=
      hi.tendsto.eventually (Ioo_mem_nhds hz.1.1 hz.1.2)
    have hLeft : ∀ᶠ u : ℂ in 𝓝 z, 0<u.re-L u.im :=
      (hr.sub hLz).tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hz.2.1))
    have hRight : ∀ᶠ u : ℂ in 𝓝 z, 0<R u.im-u.re :=
      (hRz.sub hr).tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hz.2.2))
    filter_upwards [hV,hLeft,hRight] with u hu hl hr
    exact ⟨hu,sub_pos.mp hl,sub_pos.mp hr⟩
  constructor
  · intro H
    exact graphStrip_closed_face_weighted_residue H.1.1 H.1.2 H.2.1 H.2.2
      (hD i.castSucc) (hD i.succ) (hC i.castSucc) (hC i.succ)
      (hD₂ i.castSucc) (hD₂ i.succ) hWidth hOpen (hFclosed i) (hFopen i)
  · intro H
    have hOff : w ∉ physicalClosedHorizontalStripFace x a b i := by
      intro h
      exact H ⟨⟨lt_of_le_of_ne h.1.1 hbottom.symm,lt_of_le_of_ne h.1.2 htop⟩,
        lt_of_le_of_ne h.2.1 (hEdge i.castSucc).symm,lt_of_le_of_ne h.2.2 (hEdge i.succ)⟩
    exact graphStrip_closed_face_weighted_no_pole hab
      (hD i.castSucc) (hD i.succ) (hC i.castSucc) (hC i.succ)
      (hD₂ i.castSucc) (hD₂ i.succ) hWidth hOpen (hFclosed i) (hFopen i) hOff

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_closed_height_band_face_weighted_flux
