import Nuttall.DeficitICauchyNativeSumByParent
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Fintype.BigOperators

namespace Nuttall.DeficitI
open Filter
open scoped BigOperators Topology
noncomputable section

/-- Local Cauchy receipts for a finite face partition with each shared
edge assigned to its physical left and right incident faces. A
non-physical edge is kept in the incidence set until its two banks
are shown equal; outer arcs and node excisions remain separate. -/
theorem oriented_face_cauchy_sum_with_closing_flux
    {Face Edge : Type*} [Fintype Face] [DecidableEq Face] [Fintype Edge]
    (f₀ : Face) (left right : Edge→Face) (Jplus Jminus : Edge→ℂ)
    (outer node : Face→ℂ) (H : ℂ)
    (hFace : ∀ f : Face,
      (if f=f₀ then H else 0) =
        (∑ e : Edge, if left e=f then Jplus e else 0) -
        (∑ e : Edge, if right e=f then Jminus e else 0) + outer f + node f) :
    H = (∑ e : Edge, (Jplus e - Jminus e)) + (∑ f, outer f) + ∑ f, node f := by
  classical
  have hL : (∑ f : Face, ∑ e : Edge, if left e=f then Jplus e else 0) = ∑ e, Jplus e := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [eq_comm]
  have hR : (∑ f : Face, ∑ e : Edge, if right e=f then Jminus e else 0) = ∑ e, Jminus e := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [eq_comm]
  have hSum : (∑ f : Face, if f=f₀ then H else 0) =
      ∑ f : Face, ((∑ e : Edge, if left e=f then Jplus e else 0) -
        (∑ e : Edge, if right e=f then Jminus e else 0) + outer f + node f) :=
    Finset.sum_congr rfl (fun f _ => hFace f)
  have hPick : (∑ f : Face, if f=f₀ then H else 0) = H := by simp
  rw [hPick] at hSum
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hL,hR] using hSum

/-- A finite contour exhaustion keeps actual directed edge limits
separate from infinity/node flux. C's compact transformed contour
has no K term only after its shared bank values have been proved equal. -/
theorem oriented_face_cauchy_sum_limit
    {Face Edge I : Type*} [Fintype Face] [DecidableEq Face] [Fintype Edge] {l : Filter I} [l.NeBot]
    (f₀ : Face) (left right : Edge→Face) (Jplus Jminus : I→Edge→ℂ)
    (outer node : I→Face→ℂ) (H : ℂ) (J : Edge→ℂ)
    (hFace : ∀ᶠ i in l, ∀ f : Face,
      (if f=f₀ then H else 0) =
        (∑ e : Edge, if left e=f then Jplus i e else 0) -
        (∑ e : Edge, if right e=f then Jminus i e else 0) + outer i f + node i f)
    (hJ : ∀ e, Tendsto (fun i => Jplus i e-Jminus i e) l (𝓝 (J e)))
    (hOuter : ∀ f, Tendsto (fun i => outer i f) l (𝓝 0))
    (hNode : ∀ f, Tendsto (fun i => node i f) l (𝓝 0)) :
    H = ∑ e, J e := by
  classical
  have hEq : (fun _ : I => H) =ᶠ[l] fun i =>
      (∑ e : Edge, (Jplus i e - Jminus i e)) + (∑ f, outer i f) + ∑ f, node i f :=
    hFace.mono (fun i hi => oriented_face_cauchy_sum_with_closing_flux f₀ left right
      (Jplus i) (Jminus i) (outer i) (node i) H hi)
  have hA : Tendsto (fun i => ∑ e : Edge, (Jplus i e - Jminus i e)) l (𝓝 (∑ e, J e)) :=
    tendsto_finsetSum _ (fun e _ => hJ e)
  have hO : Tendsto (fun i => ∑ f, outer i f) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (s:=Finset.univ) (fun f _ => hOuter f))
  have hN : Tendsto (fun i => ∑ f, node i f) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (s:=Finset.univ) (fun f _ => hNode f))
  have hT := (hA.add hO).add hN
  have H' : Tendsto (fun _ : I => H) l (𝓝 (∑ e, J e)) := by
    simpa only [add_zero] using hT.congr' hEq.symm
  exact tendsto_nhds_unique tendsto_const_nhds H'

/-- Exact D-indexed conclusion of a verified finite-face exhaustion.
The artificial side contains K, chart seams, and closing cuts:
its integrated jump must tend to zero before it is removed. -/
theorem actual_native_hRep_of_oriented_face_receipts
    {Parents Artificial Face I : Type*} [Fintype Parents] [Fintype Artificial] [Fintype Face] [DecidableEq Face]
    {Q : Parents → CauchyAnalyticSource}
    (RR : ∀ j, CauchyPhysicalNativeCells (Q j))
    {l : Filter I} [l.NeBot] (f₀ : Face)
    (left right : Sum (CauchyPhysicalNativeCells.Index RR) Artificial → Face)
    (Jplus Jminus : I → Sum (CauchyPhysicalNativeCells.Index RR) Artificial → ℂ)
    (outer node : I → Face → ℂ) (σ : Parents → ℂ)
    (density : CauchyPhysicalNativeCells.Index RR → CauchyArcL2) (z H : ℂ)
    (hFace : ∀ᶠ i in l, ∀ f : Face,
      (if f=f₀ then H else 0) =
        (∑ e, if left e=f then Jplus i e else 0) -
        (∑ e, if right e=f then Jminus i e else 0) + outer i f + node i f)
    (hTrue : ∀ j : CauchyPhysicalNativeCells.Index RR,
      Tendsto (fun i => Jplus i (.inl j)-Jminus i (.inl j)) l
        (𝓝 ((CauchyPhysicalNativeCells.physicalSource RR j).apply (σ j.1) (density j) z)))
    (hArtificial : ∀ j : Artificial,
      Tendsto (fun i => Jplus i (.inr j)-Jminus i (.inr j)) l (𝓝 0))
    (hOuter : ∀ f, Tendsto (fun i => outer i f) l (𝓝 0))
    (hNode : ∀ f, Tendsto (fun i => node i f) l (𝓝 0)) :
    H = ∑ j, (CauchyPhysicalNativeCells.physicalSource RR j).apply (σ j.1) (density j) z := by
  classical
  let J : Sum (CauchyPhysicalNativeCells.Index RR) Artificial → ℂ :=
    Sum.elim (fun j => (CauchyPhysicalNativeCells.physicalSource RR j).apply (σ j.1) (density j) z)
      (fun _ => 0)
  have hJ (e : Sum (CauchyPhysicalNativeCells.Index RR) Artificial) :
      Tendsto (fun i => Jplus i e-Jminus i e) l (𝓝 (J e)) := by
    cases e with
    | inl j => exact hTrue j
    | inr j => exact hArtificial j
  have hAll := oriented_face_cauchy_sum_limit f₀ left right Jplus Jminus
    outer node H J hFace hJ hOuter hNode
  simpa only [Fintype.sum_sum_type,J,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero] using hAll

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.oriented_face_cauchy_sum_with_closing_flux
#print axioms Nuttall.DeficitI.oriented_face_cauchy_sum_limit
#print axioms Nuttall.DeficitI.actual_native_hRep_of_oriented_face_receipts
