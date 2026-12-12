import Nuttall.DeficitICauchyPhysicalBandTrueEdgeAdjacency
import Mathlib.Analysis.Normed.Module.Convex

namespace Nuttall.DeficitI
open Complex Set Metric Filter TruncatedDeformation
open scoped Topology
noncomputable section

/-- Small one-sided ordinary neighborhoods of a physical height
graph are preconnected. Straighten by the actual abscissa X(y),
not by a tangent line. The boundary point and both sides are
interpreted in the same unmodified physical chart. -/
theorem physical_height_graph_strict_side_has_preconnected_nhdsWithin
    {w : ℂ} {lo hi : ℝ} (X : ℝ → ℝ) (hx : ContinuousOn X (Ioo lo hi))
    (hy : w.im ∈ Ioo lo hi) (hw : w.re = X w.im)
    (U : Set ℂ) (hU : U ∈ 𝓝 w) (west : Bool) :
    let side := {z : ℂ | if west then z.re < X z.im else X z.im < z.re}
    ∃ C : Set ℂ, IsPreconnected C ∧ C ⊆ U ∩ side ∧ C ∈ 𝓝[side] w := by
  intro side
  let ψ : ℝ × ℝ → ℂ := fun g => cartPoint (X g.2+g.1) g.2
  let u : ℝ × ℝ := (0,w.im)
  have hXu : ContinuousAt X w.im :=
    (hx w.im hy).continuousAt (Ioo_mem_nhds hy.1 hy.2)
  have hSndAt : ContinuousAt (Prod.snd : ℝ×ℝ → ℝ) u := continuous_snd.continuousAt
  have hX2 : ContinuousAt (X ∘ (Prod.snd : ℝ×ℝ → ℝ)) u :=
    ContinuousAt.comp hXu hSndAt
  have hψ : ContinuousAt ψ u := by
    unfold ψ cartPoint
    have hR : ContinuousAt (fun g : ℝ × ℝ => X g.2 + g.1) u :=
      hX2.add continuous_fst.continuousAt
    have hI : ContinuousAt (fun g : ℝ×ℝ => (g.2:ℂ)) u :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt
    have hB : ContinuousAt (fun g : ℝ×ℝ => I*(g.2:ℂ)) u :=
      (show ContinuousAt (fun _ : ℝ×ℝ => I) u from continuousAt_const).mul hI
    exact (Complex.continuous_ofReal.continuousAt.comp hR).add hB
  have he : ψ u = w := by
    exact Complex.ext ((cartPoint_re _ _).trans (by simpa only [u,add_zero] using hw.symm))
      (cartPoint_im _ _)
  have hU' : ψ ⁻¹' U ∈ 𝓝 u := hψ.preimage_mem_nhds (he.symm ▸ hU)
  obtain ⟨e,he0,hBall⟩ := Metric.mem_nhds_iff.mp hU'
  let δ := min e (min (w.im-lo) (hi-w.im))
  have hδ : 0<δ := lt_min he0 (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
  have hδe : δ≤e := min_le_left _ _
  have hδlo : δ≤w.im-lo := (min_le_right _ _).trans (min_le_left _ _)
  have hδhi : δ≤hi-w.im := (min_le_right _ _).trans (min_le_right _ _)
  let S := (if west then Ioo (-δ) 0 else Ioo (0:ℝ) δ) ×ˢ Ioo (w.im-δ) (w.im+δ)
  let C := ψ '' S
  have hSconv : Convex ℝ S := by
    cases west <;> exact (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hS (g : ℝ×ℝ) (hg : g∈S) :
      |g.1|<δ ∧ |g.2-w.im|<δ ∧ g.2∈Ioo lo hi ∧
        (if west then g.1<0 else 0<g.1) := by
    have hY : |g.2-w.im|<δ := abs_lt.mpr ⟨by linarith only [hg.2.1],by linarith only [hg.2.2]⟩
    have hB : g.2 ∈ Ioo lo hi := ⟨by linarith only [hg.2.1,hδlo],by linarith only [hg.2.2,hδhi]⟩
    cases west
    · have hM : g.1∈Ioo 0 δ := hg.1
      exact ⟨by simpa only [abs_of_pos hM.1] using hM.2,hY,hB,hM.1⟩
    · have hM : g.1∈Ioo (-δ) 0 := hg.1
      exact ⟨by rw [abs_of_neg hM.2]; linarith only [hM.1],hY,hB,hM.2⟩
  have hψS : ContinuousOn ψ S := by
    have ha : ContinuousOn (fun g : ℝ×ℝ => X g.2) S :=
      hx.comp continuous_snd.continuousOn (fun g hg => (hS g hg).2.2.1)
    have hr : ContinuousOn (fun g : ℝ×ℝ => X g.2+g.1) S := ha.add continuous_fst.continuousOn
    have hi : ContinuousOn (fun g : ℝ×ℝ => (g.2:ℂ)) S :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn
    unfold ψ cartPoint
    have hi' : ContinuousOn (fun g : ℝ×ℝ => I*(g.2:ℂ)) S :=
      (show ContinuousOn (fun _ : ℝ×ℝ => I) S from continuousOn_const).mul hi
    exact (Complex.continuous_ofReal.comp_continuousOn hr).add hi'
  have hImage : C ⊆ U ∩ side := by
    rintro z ⟨g,hg,rfl⟩
    have hg' := hS g hg
    have hBall' : g∈ball u e := by
      rw [mem_ball,Prod.dist_eq]
      change max (dist g.1 0) (dist g.2 w.im)<e
      rw [Real.dist_eq,Real.dist_eq,sub_zero]
      exact max_lt_iff.mpr ⟨hg'.1.trans_le hδe,hg'.2.1.trans_le hδe⟩
    refine ⟨hBall hBall',?_⟩
    change if west then (ψ g).re<X (ψ g).im else X (ψ g).im<(ψ g).re
    simp only [ψ,cartPoint_re,cartPoint_im]
    cases west
    · exact lt_add_of_pos_right _ hg'.2.2.2
    · exact add_lt_of_neg_right _ hg'.2.2.2
  have hXcomp : ContinuousAt (fun z : ℂ => X z.im) w := hXu.comp Complex.continuous_im.continuousAt
  have hD : ContinuousAt (fun z : ℂ => z.re-X z.im) w :=
    Complex.continuous_re.continuousAt.sub hXcomp
  have hB : ∀ᶠ z : ℂ in 𝓝 w, |z.re-X z.im|<δ := by
    have h0 : |w.re-X w.im|<δ := by rw [hw,sub_self,abs_zero]; exact hδ
    exact hD.abs.eventually (Iio_mem_nhds h0)
  have hY : ∀ᶠ z : ℂ in 𝓝 w, z.im∈Ioo (w.im-δ) (w.im+δ) :=
    Complex.continuous_im.continuousAt.eventually (Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ))
  refine ⟨C,hSconv.isPreconnected.image ψ hψS,hImage,?_⟩
  have hBd : ∀ᶠ z : ℂ in 𝓝[side] w, |z.re-X z.im|<δ := hB.filter_mono nhdsWithin_le_nhds
  have hYd : ∀ᶠ z : ℂ in 𝓝[side] w, z.im∈Ioo (w.im-δ) (w.im+δ) :=
    hY.filter_mono nhdsWithin_le_nhds
  filter_upwards [hBd,hYd,self_mem_nhdsWithin] with z hzN hzY hzS
  let g : ℝ×ℝ := (z.re-X z.im,z.im)
  have hg : g∈S := by
    refine ⟨?_,hzY⟩
    change (if west then z.re<X z.im else X z.im<z.re) at hzS
    cases west
    · exact ⟨sub_pos.mpr hzS,(abs_lt.mp hzN).2⟩
    · exact ⟨(abs_lt.mp hzN).1,sub_neg.mpr hzS⟩
  refine ⟨g,hg,Complex.ext ?_ (cartPoint_im _ _)⟩
  rw [show (ψ g).re=X z.im+(z.re-X z.im) from cartPoint_re _ _]
  ring

end
end Nuttall.DeficitI
