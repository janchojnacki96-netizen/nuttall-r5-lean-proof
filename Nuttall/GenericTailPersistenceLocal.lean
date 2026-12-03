import Nuttall.GenericTailWronskianPersistence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace Nuttall

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-- Smoothly modify a function to the left of an interior point without
changing it on the right, where only local smoothness was given. -/
theorem exists_global_contDiff_eqOn_right {g : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    {d : ℕ} (hg : ContDiffOn ℝ d g (Ioi a)) :
    ∃ G : ℝ → ℝ, ContDiff ℝ d G ∧ EqOn G g (Ici c) := by
  let b := (a+c)/2
  have hab : a < b := by dsimp [b]; linarith
  have hbc : b < c := by dsimp [b]; linarith
  let χ (x : ℝ) := Real.smoothTransition ((x-b)/(c-b))
  have hχ : ContDiff ℝ d χ := by
    apply Real.smoothTransition.contDiff.comp
    exact (contDiff_id.sub contDiff_const).div_const _
  refine ⟨fun x => χ x * g x, contDiff_iff_contDiffAt.2 (fun x => ?_), ?_⟩
  · by_cases hx : a < x
    · exact hχ.contDiffAt.mul (hg.contDiffAt (isOpen_Ioi.mem_nhds hx))
    · have hxb : x < b := (le_of_not_gt hx).trans_lt hab
      apply (contDiffAt_const : ContDiffAt ℝ d (fun _ : ℝ => (0:ℝ)) x).congr_of_eventuallyEq
      filter_upwards [isOpen_Iio.mem_nhds hxb] with y hy
      have hy' : (y-b)/(c-b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_of_lt (mem_Iio.mp hy))) (sub_nonneg.mpr hbc.le)
      simp [χ,Real.smoothTransition.zero_of_nonpos hy']
  · intro x hx
    have H : 1 ≤ (x-b)/(c-b) := (one_le_div (sub_pos.mpr hbc)).2
      (sub_le_sub_right (mem_Ici.mp hx) _)
    simp [χ,Real.smoothTransition.one_of_one_le H]

private theorem wronskian_congr_nhds {g G : ℝ → ℝ} {t : ℝ}
    (h : G =ᶠ[𝓝 t] g) (p : ℕ) :
    wronskian G p t = wronskian g p t := by
  unfold wronskian
  congr 1
  ext i j
  exact h.iteratedDeriv_eq _

/-- Interior version of the strict persistence lemma with only smoothness
on the open tail. Evaluation at the endpoint is deliberately separate. -/
theorem genericTail_preserves_strict_wronskian_signs_interior (g : ℝ → ℝ)
    (r : ℕ) (a : ℝ)
    (hg : ContDiffOn ℝ ((2*(r-1) : ℕ) : ℕ∞ω) g (Ioi a))
    (hIntegrable : ∀ j ≤ 2*(r-1), IntegrableOn (iteratedDeriv j g) (Ici a))
    (hlim : ∀ j < 2*(r-1), Tendsto (iteratedDeriv j g) atTop (𝓝 0))
    (hW : ∀ p, 1 ≤ p → p ≤ r → ∀ t > a, 0 < kernelMinorSign p * wronskian g p t) :
    ∀ p, 1 ≤ p → p ≤ r → ∀ t > a, 0 < kernelMinorSign p * wronskian (genericTail g) p t := by
  intro p hp hpr t ht
  let c := (a+t)/2
  have hac : a < c := by dsimp [c]; linarith
  have hct : c < t := by dsimp [c]; linarith
  obtain ⟨G,hG,eG⟩ := exists_global_contDiff_eqOn_right hac hg
  have eN (x : ℝ) (hx : c < x) : G =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact eG (le_of_lt (mem_Ioi.mp hy))
  have hd (j : ℕ) : EqOn (iteratedDeriv j g) (iteratedDeriv j G) (Ici t) := by
    intro x hx
    exact ((eN x (hct.trans_le (mem_Ici.mp hx))).iteratedDeriv_eq j).symm
  have hi (j : ℕ) (hj : j ≤ 2*(r-1)) : IntegrableOn (iteratedDeriv j G) (Ici t) :=
    ((hIntegrable j hj).mono_set (Ici_subset_Ici.mpr ht.le)).congr_fun (hd j) measurableSet_Ici
  have hl (j : ℕ) (hj : j < 2*(r-1)) : Tendsto (iteratedDeriv j G) atTop (𝓝 0) := by
    apply (hlim j hj).congr'
    filter_upwards [eventually_ge_atTop t] with x hx
    exact hd j hx
  have hW' (q : ℕ) (hq : 1 ≤ q) (hqr : q ≤ r) (s : ℝ) (hs : t ≤ s) :
      0 < kernelMinorSign q * wronskian G q s := by
    rw [wronskian_congr_nhds (eN s (hct.trans_le hs)) q]
    exact hW q hq hqr s (ht.trans_le hs)
  have tail_eq : genericTail G =ᶠ[𝓝 t] genericTail g := by
    filter_upwards [isOpen_Ioi.mem_nhds hct] with y hy
    apply setIntegral_congr_fun measurableSet_Ici
    intro z hz
    exact eG ((le_of_lt (mem_Ioi.mp hy)).trans (mem_Ici.mp hz))
  rw [← wronskian_congr_nhds tail_eq p]
  exact genericTail_preserves_strict_wronskian_signs G r t hG hi hl hW' p hp hpr t le_rfl

#print axioms exists_global_contDiff_eqOn_right
#print axioms genericTail_preserves_strict_wronskian_signs_interior

end Nuttall
