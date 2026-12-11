import Nuttall.DeficitICauchyOrderedHeightFiberFaces

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation
open scoped Topology
noncomputable section

/-- The finitely indexed open graph-strip face in one actual band. -/
def physicalHorizontalStripFace {n : ℕ} (x : Fin (n+1)→ℝ→ℝ)
    (a b : ℝ) (i : Fin n) : Set ℂ :=
  {z : ℂ | z.im∈Ioo a b ∧ x i.castSucc z.im<z.re ∧ z.re<x i.succ z.im}

/-- The exact two adjacent open faces at a regular ordered height
edge. Nearby off-edge points cannot land in any foreign strip.
Orientation is determined separately by the actual signed tangent,
so this theorem does not pick a side from native traversal alone. -/
theorem physical_ordered_band_true_edge_adjacent_faces
    {n : ℕ} {x : Fin (n+2)→ℝ→ℝ} {a b y₀ : ℝ}
    (hY : y₀∈Ioo a b)
    (hC : ∀ e, ContinuousOn (x e) (Ioo a b))
    (hOrder : ∀ y∈Ioo a b, StrictMono (fun e => x e y))
    (i : Fin n) :
    let mid := i.succ.castSucc
    let w₀ := cartPoint (x mid y₀) y₀
    ∀ᶠ w in 𝓝 w₀,
      w.im∈Ioo a b ∧
      (w.re < x mid w.im ↔ w∈physicalHorizontalStripFace x a b i.castSucc) ∧
      (x mid w.im < w.re ↔ w∈physicalHorizontalStripFace x a b i.succ) ∧
      (∀ e : Fin (n+2), e≠mid → w.re≠x e w.im) := by
  intro mid w₀
  let left := i.castSucc.castSucc
  let right := i.succ.succ
  have hLM : left<mid := by
    change i.val < i.val + 1
    omega
  have hMR : mid<right := by
    change i.val + 1 < i.val + 1 + 1
    omega
  have hm : w₀.im=y₀ := cartPoint_im _ _
  have hr : w₀.re=x mid y₀ := cartPoint_re _ _
  have hy : w₀.im∈Ioo a b := hm.symm ▸ hY
  have hL0 : x left w₀.im < w₀.re := by
    rw [hm,hr]
    exact hOrder y₀ hY hLM
  have hR0 : w₀.re < x right w₀.im := by
    rw [hm,hr]
    exact hOrder y₀ hY hMR
  have himC : ContinuousAt Complex.im w₀ := Complex.continuous_im.continuousAt
  have hreC : ContinuousAt Complex.re w₀ := Complex.continuous_re.continuousAt
  have hLC : ContinuousAt (x left) w₀.im := (hC left).continuousAt (Ioo_mem_nhds hy.1 hy.2)
  have hRC : ContinuousAt (x right) w₀.im := (hC right).continuousAt (Ioo_mem_nhds hy.1 hy.2)
  have hLP : ContinuousAt ((x left) ∘ Complex.im) w₀ := hLC.comp himC
  have hRP : ContinuousAt ((x right) ∘ Complex.im) w₀ := hRC.comp himC
  have hL : ContinuousAt (fun w : ℂ => w.re-x left w.im) w₀ := hreC.sub hLP
  have hR : ContinuousAt (fun w : ℂ => x right w.im-w.re) w₀ := hRP.sub hreC
  have hYL : ∀ᶠ w : ℂ in 𝓝 w₀, w.im∈Ioo a b :=
    Complex.continuous_im.continuousAt.tendsto.eventually (Ioo_mem_nhds hy.1 hy.2)
  have hWl : ∀ᶠ w : ℂ in 𝓝 w₀, 0<w.re-x left w.im :=
    hL.tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hL0))
  have hWr : ∀ᶠ w : ℂ in 𝓝 w₀, 0<x right w.im-w.re :=
    hR.tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hR0))
  have hMid : i.castSucc.succ=mid := Fin.ext rfl
  filter_upwards [hYL,hWl,hWr] with w hw hwl hwr
  have hwl' := sub_pos.mp hwl
  have hwr' := sub_pos.mp hwr
  refine ⟨hw,?_,?_,?_⟩
  · change w.re < x mid w.im ↔
      w.im∈Ioo a b ∧ x left w.im<w.re ∧ w.re<x i.castSucc.succ w.im
    rw [hMid]
    exact ⟨fun h => ⟨hw,hwl',h⟩,fun h => h.2.2⟩
  · change x mid w.im<w.re ↔
      w.im∈Ioo a b ∧ x mid w.im<w.re ∧ w.re<x right w.im
    exact ⟨fun h => ⟨hw,h,hwr'⟩,fun h => h.2.1⟩
  · intro e he
    rcases lt_or_gt_of_ne he with h | h
    · have hle : e≤left := by
        change e.val ≤ i.val
        change e.val < i.val + 1 at h
        omega
      exact (((hOrder w.im hw).monotone hle).trans_lt hwl').ne'
    · have hle : right≤e := by
        change i.val + 1 + 1 ≤ e.val
        change i.val + 1 < e.val at h
        omega
      exact (hwr'.trans_le ((hOrder w.im hw).monotone hle)).ne

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_ordered_band_true_edge_adjacent_faces
