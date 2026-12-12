import Nuttall.DeficitICauchyPhysicalClosedBandFaceWeightedFlux
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set LensCommonCollar
open scoped BigOperators Topology
noncomputable section

/-- One residue receipt used after the physical height atlas selects
a target. Outside the CLOSED face, no value of either graph at the
out-of-band target height is inspected. -/
theorem physical_closed_height_band_face_weighted_flux_by_pole_location
    {n : ℕ} {a b : ℝ} (hab : a≤b)
    (x x₁ x₂ : Fin (n+1)→ℝ→ℝ) (G : Fin n→ℂ→ℂ) (w : ℂ) (i : Fin n)
    (hD : ∀ e y, y∈Icc a b → HasDerivAt (x e) (x₁ e y) y)
    (hC : ∀ e, ContinuousOn (x₁ e) (Icc a b))
    (hD₂ : ∀ e y, y∈Ioo a b → HasDerivAt (x₁ e) (x₂ e y) y)
    (hOrder : ∀ y∈Icc a b, StrictMono (fun e => x e y))
    (hClosed : ContinuousOn (G i) (physicalClosedHorizontalStripFace x a b i))
    (hOpen : DifferentiableOn ℂ (G i) (physicalHorizontalStripFace x a b i)) :
    (w∈physicalHorizontalStripFace x a b i →
      physicalClosedBandFaceWeightedFlux x x₁ a b G w i=(2*(Real.pi:ℂ)*I)*G i w) ∧
    (w∉physicalClosedHorizontalStripFace x a b i →
      physicalClosedBandFaceWeightedFlux x x₁ a b G w i=0) := by
  let L := x i.castSucc
  let R := x i.succ
  have hIndex : i.castSucc < i.succ := by
    change i.val < i.val + 1
    omega
  have hWidth (y : ℝ) (hy : y∈Icc a b) : L y<R y := hOrder y hy hIndex
  have hIsOpen : IsOpen {z : ℂ | z.im∈Ioo a b ∧ z.re∈Ioo (L z.im) (R z.im)} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hy := Ioo_subset_Icc_self hz.1
    have hI : ContinuousAt Complex.im z := Complex.continuous_im.continuousAt
    have hR : ContinuousAt Complex.re z := Complex.continuous_re.continuousAt
    have hLz : ContinuousAt (L ∘ Complex.im) z := (hD i.castSucc z.im hy).continuousAt.comp hI
    have hRz : ContinuousAt (R ∘ Complex.im) z := (hD i.succ z.im hy).continuousAt.comp hI
    have hY : ∀ᶠ s : ℂ in 𝓝 z, s.im∈Ioo a b :=
      hI.tendsto.eventually (Ioo_mem_nhds hz.1.1 hz.1.2)
    have hL : ∀ᶠ s : ℂ in 𝓝 z, 0<s.re-L s.im :=
      (hR.sub hLz).tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hz.2.1))
    have hR' : ∀ᶠ s : ℂ in 𝓝 z, 0<R s.im-s.re :=
      (hRz.sub hR).tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hz.2.2))
    filter_upwards [hY,hL,hR'] with s hs hl hr
    exact ⟨hs,sub_pos.mp hl,sub_pos.mp hr⟩
  constructor
  · intro hw
    exact graphStrip_closed_face_weighted_residue hw.1.1 hw.1.2 hw.2.1 hw.2.2
      (hD i.castSucc) (hD i.succ) (hC i.castSucc) (hC i.succ)
      (hD₂ i.castSucc) (hD₂ i.succ) hWidth hIsOpen hClosed hOpen
  · exact graphStrip_closed_face_weighted_no_pole hab (hD i.castSucc) (hD i.succ)
      (hC i.castSucc) (hC i.succ) (hD₂ i.castSucc) (hD₂ i.succ) hWidth hIsOpen hClosed hOpen

/-- Sum the actual trimmed face residues on a fixed stopped-height
stack. The analyticity/completion on each face is explicit; the only
pole is the previously selected dependent face, not a residue for
every band. The residue uses the same single physical H and gauge. -/
theorem actual_stopped_H_trimmed_stack_sum_weighted_residue
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (w : ℂ) (j : Fin 2)
    {n : ℕ} (m : Fin n→ℕ) (lo hi : Fin n→ℝ)
    (X X₁ X₂ : (k : Fin n)→Fin (m k+1)→ℝ→ℝ)
    (G : (k : Fin n)→Fin (m k)→ℂ→ℂ)
    (target : Sigma (fun k : Fin n => Fin (m k)))
    (hY : ∀ k, lo k≤hi k)
    (hD : ∀ k e y, y∈Icc (lo k) (hi k) → HasDerivAt (X k e) (X₁ k e y) y)
    (hC : ∀ k e, ContinuousOn (X₁ k e) (Icc (lo k) (hi k)))
    (hD₂ : ∀ k e y, y∈Ioo (lo k) (hi k) → HasDerivAt (X₁ k e) (X₂ k e y) y)
    (hOrder : ∀ k y, y∈Icc (lo k) (hi k) → StrictMono (fun e => X k e y))
    (hClosed : ∀ k i, ContinuousOn (G k i) (physicalClosedHorizontalStripFace (X k) (lo k) (hi k) i))
    (hOpen : ∀ k i, DifferentiableOn ℂ (G k i) (physicalHorizontalStripFace (X k) (lo k) (hi k) i))
    (hHere : w∈physicalHorizontalStripFace (X target.1) (lo target.1) (hi target.1) target.2)
    (hElse : ∀ k (i : Fin (m k)), (Sigma.mk k i)≠target →
      w∉physicalClosedHorizontalStripFace (X k) (lo k) (hi k) i)
    (hSame : ∀ k i, EqOn (G k i)
      (fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp j)
      (physicalHorizontalStripFace (X k) (lo k) (hi k) i)) :
    (∑ i : Sigma (fun k : Fin n => Fin (m k)),
      physicalClosedBandFaceWeightedFlux (X i.1) (X₁ i.1) (lo i.1) (hi i.1) (G i.1) w i.2) =
      (2*(Real.pi:ℂ)*I)*(d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell w).ofLp j := by
  classical
  let QF := fun i : Sigma (fun k : Fin n => Fin (m k)) =>
    physicalClosedBandFaceWeightedFlux (X i.1) (X₁ i.1) (lo i.1) (hi i.1) (G i.1) w i.2
  have hp (i : Sigma (fun k : Fin n => Fin (m k))) :=
    physical_closed_height_band_face_weighted_flux_by_pole_location
      (hY i.1) (X i.1) (X₁ i.1) (X₂ i.1) (G i.1) w i.2
      (hD i.1) (hC i.1) (hD₂ i.1) (hOrder i.1) (hClosed i.1 i.2) (hOpen i.1 i.2)
  have hZero (i : Sigma (fun k : Fin n => Fin (m k))) (hi' : i≠target) : QF i=0 :=
    (hp i).2 (hElse i.1 i.2 hi')
  change (∑ i, QF i) = _
  rw [Finset.sum_eq_single target (fun i _ hi' => hZero i hi') (by simp)]
  have hh := (hp target).1 hHere
  change QF target = _ at hh
  rw [hh,hSame target.1 target.2 hHere]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_closed_height_band_face_weighted_flux_by_pole_location
#print axioms Nuttall.DeficitI.actual_stopped_H_trimmed_stack_sum_weighted_residue
