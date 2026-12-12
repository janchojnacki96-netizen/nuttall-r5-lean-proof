import Nuttall.DeficitICauchyPhysicalClosedBandFaceWeightedFlux
import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump
import Mathlib.Order.Filter.Finite

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedRoot
open scoped Topology
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Select the actual unique residue face on a fixed finite stack of
ordered physical bands. The graph labels can differ between bands,
and the number of active native fragments can change across an event.
All other CLOSED trimmed faces miss the target. Auxiliary K is only
excluded at this first (dense) set of target points, not made a D9
operator source. Arbitrary extensions of graphs outside their own
height band are never used to exclude the pole. -/
theorem actual_height_stack_unique_trimmed_residue_face_on_carrier
    (Carrier : Set ℂ) {Levels : Set ℝ}
    {n : ℕ} (y : Fin (n+1)→ℝ) (hy : StrictMono y)
    (hScheduled : range y ⊆ Levels)
    (m : Fin n→ℕ) (X : (k : Fin n)→Fin (m k+1)→ℝ→ℝ)
    {xL xR : ℝ}
    (hFirst : ∀ k s, s∈Ioo (y k.castSucc) (y k.succ) → X k 0 s=xL)
    (hLast : ∀ k s, s∈Ioo (y k.castSucc) (y k.succ) → X k (Fin.last (m k)) s=xR)
    (hOrder : ∀ k s, s∈Ioo (y k.castSucc) (y k.succ) → StrictMono (fun e => X k e s))
    (w : ℂ) (hY₁ : y 0< w.im) (hY₂ : w.im< y (Fin.last n))
    (hW₁ : xL< w.re) (hW₂ : w.re< xR) (hEvent : w.im∉Levels) :
    (∀ k e s, s∈Ioo (y k.castSucc) (y k.succ) →
      e≠0 → e≠ Fin.last (m k) → cartPoint (X k e s) s∈Carrier) →
    w∉Carrier →
    ∃ target : Sigma (fun k : Fin n => Fin (m k)),
       (∀ e, w.re≠ X target.1 e w.im) ∧
       ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
         (∀ k : Fin n, y k.castSucc+δ< y k.succ-δ) ∧
         w∈physicalHorizontalStripFace (X target.1) (y target.1.castSucc+δ)
           (y target.1.succ-δ) target.2 ∧
         (∀ (k : Fin n) (i : Fin (m k)), (Sigma.mk k i)≠ target →
           w∉physicalClosedHorizontalStripFace (X k) (y k.castSucc+δ) (y k.succ-δ) i) := by
  intro hEdges hOff
  have hYOff (j : Fin (n+1)) : y j≠ w.im :=
    fun h => hEvent (hScheduled ⟨j,h⟩)
  obtain ⟨k,hk,_⟩ := ordered_height_fiber_unique_adjacent_face y hy hY₁ hY₂ hYOff
  have hW : w.im∈Ioo (y k.castSucc) (y k.succ) := hk
  have hRe₀ : X k 0 w.im< w.re := by rwa [hFirst k w.im hW]
  have hRe₁ : w.re< X k (Fin.last (m k)) w.im := by rwa [hLast k w.im hW]
  have hE (j : Fin (m k+1)) : X k j w.im≠ w.re := by
    intro he
    by_cases h0 : j=0
    · exact hRe₀.ne (by simpa only [h0] using he)
    by_cases h1 : j=Fin.last (m k)
    · exact hRe₁.ne' (by simpa only [h1] using he)
    have hP : cartPoint (X k j w.im) w.im=w := by
      apply Complex.ext
      · exact (cartPoint_re _ _).trans he
      · exact cartPoint_im _ _
    have hp := hEdges k j w.im hW h0 h1
    rw [hP] at hp
    exact hOff hp
  obtain ⟨i,hi,_⟩ := ordered_height_fiber_unique_adjacent_face
    (fun e => X k e w.im) (hOrder k w.im hW) hRe₀ hRe₁ hE
  refine ⟨Sigma.mk k i,fun e => (hE e).symm,?_⟩
  have hNear {e : ℝ} (he : 0< e) : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), δ< e := by
    have hp : Iio e ∈ 𝓝[>] (0:ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)
    exact hp
  have hBoth : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      ∀ j : Fin n, δ<(y j.succ-y j.castSucc)/2 := by
    have hn : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
        ∀ j : Fin n, j∈(Set.univ : Set (Fin n)) → δ<(y j.succ-y j.castSucc)/2 := by
      apply (Set.finite_univ.eventually_all).mpr
      intro j _
      have hlt : j.castSucc< j.succ := by
        change j.val< j.val+1
        omega
      exact hNear (div_pos (sub_pos.mpr (hy hlt)) (by norm_num))
    exact hn.mono (fun _ h j => h j (mem_univ j))
  have hPos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0< δ := self_mem_nhdsWithin
  filter_upwards [hPos,hBoth,hNear (sub_pos.mpr hW.1),hNear (sub_pos.mpr hW.2)]
    with δ hδ hδAll hδL hδR
  have hIn : w.im∈Ioo (y k.castSucc+δ) (y k.succ-δ) :=
    ⟨by linarith only [hδL],by linarith only [hδR]⟩
  refine ⟨fun j => by linarith only [hδAll j],⟨hIn,hi⟩,?_⟩
  intro j e he hClosed
  change w.im∈Icc (y j.castSucc+δ) (y j.succ-δ) ∧
    w.re∈Icc (X j e.castSucc w.im) (X j e.succ w.im) at hClosed
  rcases lt_trichotomy j k with hj|hjk|hj
  · have hIndex : j.succ≤ k.castSucc := by
      change j.val+1≤ k.val
      change j.val< k.val at hj
      omega
    linarith only [hClosed.1.2,hW.1,hy.monotone hIndex,hδ]
  · subst j
    have hNe : e≠ i := fun hi' => he (by cases hi'; rfl)
    rcases lt_or_gt_of_ne hNe with hLt|hGt
    · have hIndex : e.succ≤ i.castSucc := by
        change e.val+1≤ i.val
        change e.val< i.val at hLt
        omega
      exact (not_lt_of_ge (hClosed.2.2.trans ((hOrder k w.im hW).monotone hIndex))) hi.1
    · have hIndex : i.succ≤ e.castSucc := by
        change i.val+1≤ e.val
        change i.val< e.val at hGt
        omega
      exact (not_lt_of_ge (((hOrder k w.im hW).monotone hIndex).trans hClosed.2.1)) hi.2
  · have hIndex : k.succ≤ j.castSucc := by
      change k.val+1≤ j.val
      change k.val< j.val at hj
      omega
    linarith only [hClosed.1.1,hW.2,hy.monotone hIndex,hδ]

set_option maxHeartbeats 1500000 in
theorem actual_stopped_height_stack_unique_trimmed_residue_face
    {ι : Type*} [Fintype ι] (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {b : ℝ} {χ : ℝ→ℝ} {Levels : Set ℝ}
    {n : ℕ} (y : Fin (n+1)→ℝ) (hy : StrictMono y)
    (hScheduled : range y ⊆ Levels)
    (m : Fin n→ℕ) (X : (k : Fin n)→Fin (m k+1)→ℝ→ℝ)
    {xL xR : ℝ}
    (hFirst : ∀ k s, s∈Ioo (y k.castSucc) (y k.succ) → X k 0 s=xL)
    (hLast : ∀ k s, s∈Ioo (y k.castSucc) (y k.succ) → X k (Fin.last (m k)) s=xR)
    (hOrder : ∀ k s, s∈Ioo (y k.castSucc) (y k.succ) → StrictMono (fun e => X k e s))
    (w : ℂ) (hY₁ : y 0< w.im) (hY₂ : w.im< y (Fin.last n))
    (hW₁ : xL< w.re) (hW₂ : w.re< xR) (hEvent : w.im∉Levels) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let Carrier := (⋃ j, (A j).closedSource) ∪ curvedCut b χ
    (∀ k e s, s∈Ioo (y k.castSucc) (y k.succ) →
      e≠0 → e≠ Fin.last (m k) → cartPoint (X k e s) s∈Carrier) →
    w∉Carrier →
    ∃ target : Sigma (fun k : Fin n => Fin (m k)),
       (∀ e, w.re≠ X target.1 e w.im) ∧
       ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
         (∀ k : Fin n, y k.castSucc+δ< y k.succ-δ) ∧
         w∈physicalHorizontalStripFace (X target.1) (y target.1.castSucc+δ)
           (y target.1.succ-δ) target.2 ∧
         (∀ (k : Fin n) (i : Fin (m k)), (Sigma.mk k i)≠ target →
           w∉physicalClosedHorizontalStripFace (X k) (y k.castSucc+δ) (y k.succ-δ) i) := by
  intro A Carrier hEdges hOff
  exact actual_height_stack_unique_trimmed_residue_face_on_carrier Carrier y hy hScheduled m X
    hFirst hLast hOrder w hY₁ hY₂ hW₁ hW₂ hEvent hEdges hOff

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_height_stack_unique_trimmed_residue_face
