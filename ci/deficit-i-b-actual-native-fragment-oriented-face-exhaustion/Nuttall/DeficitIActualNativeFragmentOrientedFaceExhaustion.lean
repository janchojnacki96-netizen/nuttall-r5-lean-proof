import Nuttall.DeficitICauchyOrientedFaceExhaustion
import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory
open scoped BigOperators Topology
noncomputable section

set_option maxHeartbeats 2400000 in
/-- The physical face atlas may cut one native D9 source into several
edges, each incident to its own fixed pair of faces. Sum those edges
first and only then reassemble them on the original native index.
No change to H, orientation, density, or the native supports occurs. -/
theorem actual_native_hRep_of_fragment_oriented_face_receipts
    {ι Artificial Face I : Type*} [Fintype ι] [Fintype Artificial] [Fintype Face] [DecidableEq Face]
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool→ℝ) (kind : Bool→ι→D8StoppedContinuationDirection)
    (count : D8StoppedArcIndex E M R→ℕ)
    (K : ∀ j, Fin (count j)→Set ℝ)
    (H : ℂ→D8Row) (Hminus : D8StoppedArcIndex E M R→ℝ→D8Row)
    (Δ : D8StoppedArcIndex E M R→ℝ→D8JumpMatrix) (z : ℂ) (k : Fin 2)
    {l : Filter I} [l.NeBot] (f₀ : Face) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let ε := fun j : D8StoppedArcIndex E M R => d8StoppedContourOrientation circle kind j.1
    let Fragment := Sigma fun j : D8StoppedArcIndex E M R => Fin (count j)
    let Edge := Sum Fragment Artificial
    let G := fun j s =>
      (cauchyArcCauchyScale (ε j:ℂ) * ((A j).tangent s/((A j).point s-z))) *
        (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    (∀ j, (⋃ f, K j f)=(A j).support) →
    (∀ j, Pairwise (fun u v => AEDisjoint volume (K j u) (K j v))) →
    (∀ j f, NullMeasurableSet (K j f) volume) →
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    ∀ (left right : Edge→Face)
      (Jplus Jminus : I→Edge→ℂ) (outer node : I→Face→ℂ),
    (∀ᶠ i in l, ∀ f : Face,
      (if f=f₀ then (H z).ofLp k else 0) =
        (∑ e, if left e=f then Jplus i e else 0) -
        (∑ e, if right e=f then Jminus i e else 0) + outer i f + node i f) →
    (∀ f : Fragment, Tendsto (fun i => Jplus i (.inl f)-Jminus i (.inl f)) l
      (𝓝 (∫ s in K f.1 f.2, G f.1 s))) →
    (∀ e : Artificial, Tendsto (fun i => Jplus i (.inr e)-Jminus i (.inr e)) l (𝓝 0)) →
    (∀ f, Tendsto (fun i => outer i f) l (𝓝 0)) →
    (∀ f, Tendsto (fun i => node i f) l (𝓝 0)) →
    (H z).ofLp k= ∑ j, ∫ s in (A j).support, G j s := by
  intro A ε Fragment Edge G hCover hDisj hMeas hInt left right Jplus Jminus outer node
    hFace hTrue hArtificial hOuter hNode
  classical
  let J : Edge→ℂ := Sum.elim (fun f : Fragment => ∫ s in K f.1 f.2, G f.1 s) (fun _ => 0)
  have hJ (e : Edge) : Tendsto (fun i => Jplus i e-Jminus i e) l (𝓝 (J e)) := by
    cases e with
    | inl f => exact hTrue f
    | inr f => exact hArtificial f
  have hAll := oriented_face_cauchy_sum_limit f₀ left right Jplus Jminus
    outer node ((H z).ofLp k) J hFace hJ hOuter hNode
  have hTrueSum : (H z).ofLp k=∑ f : Fragment, ∫ s in K f.1 f.2, G f.1 s := by
    change (H z).ofLp k = ∑ e : Sum Fragment Artificial,
      Sum.elim (fun f : Fragment => ∫ s in K f.1 f.2, G f.1 s) (fun _ => (0:ℂ)) e at hAll
    rw [Fintype.sum_sum_type] at hAll
    simpa only [Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero] using hAll
  have hOne (j : D8StoppedArcIndex E M R) :
      (∑ f : Fin (count j), ∫ s in K j f, G j s) = ∫ s in (A j).support, G j s := by
    have hUni : IntegrableOn (G j) (⋃ f, K j f) := by rw [hCover j]; exact hInt j
    have hSum := integral_iUnion_ae (ι:=Fin (count j)) (f:=G j) (hMeas j) (hDisj j) hUni
    rw [hCover j,tsum_fintype] at hSum
    exact hSum.symm
  calc
    _ = ∑ f : Fragment, ∫ s in K f.1 f.2, G f.1 s := hTrueSum
    _ = ∑ j : D8StoppedArcIndex E M R, ∑ f : Fin (count j), ∫ s in K j f, G j s := by
      exact Fintype.sum_sigma _
    _ = _ := Finset.sum_congr rfl (fun j _ => hOne j)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_hRep_of_fragment_oriented_face_receipts
