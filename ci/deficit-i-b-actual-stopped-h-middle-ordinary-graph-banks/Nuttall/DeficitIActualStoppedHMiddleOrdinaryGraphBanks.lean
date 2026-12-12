import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIOpenedGraphLipBankLabels

namespace Nuttall.DeficitI
open Complex Set Filter LensCommonCollar
open scoped Topology
noncomputable section

/-- The exact middle G selector (including either genuine splice)
has ordinary west/east raw-H banks at any disk-exterior ordered
point of the left or right rail. This is a full physical side
limit, not an upgrade of a normal trace. -/
theorem actual_stopped_H_middle_ordinary_graph_banks
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (right : Bool) {w : ℂ}
    (hY : w.im∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true))
    (hDisk : ∀ tip : Bool, (E tip).ρ < ‖w-(E tip).chart.tip‖) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let Raw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
    let west := if right then some false else none
    let east := if right then none else some true
    w.re = G right w.im →
    ContinuousAt (G false) w.im → ContinuousAt (G true) w.im → ContinuousAt χ w.im →
    G false w.im < χ w.im → χ w.im < G true w.im →
    (∀ j : Fin 2, ContinuousAt (fun z => (Raw west z).ofLp j) w ∧
      ContinuousAt (fun z => (Raw east z).ofLp j) w) →
    ∀ j : Fin 2,
      Tendsto (fun z => (H z).ofLp j) (𝓝[{z : ℂ | z.re<G right z.im}] w) (𝓝 ((Raw west w).ofLp j)) ∧
      Tendsto (fun z => (H z).ofLp j) (𝓝[{z : ℂ | G right z.im<z.re}] w) (𝓝 ((Raw east w).ofLp j)) := by
  intro G H Raw west east hAt hL hR hχ hO₁ hO₂ hCont j
  let West := {z : ℂ | z.re<G right z.im}
  let East := {z : ℂ | G right z.im<z.re}
  let Y := fun z : ℂ => openedGraphLipRegion (G false) (G true) χ z
  have hZ : ∀ᶠ z : ℂ in 𝓝 w, H z=Raw (Y z) z := by
    have hY' : ∀ᶠ z : ℂ in 𝓝 w, z.im ∈ Ioo (d8ActualStoppedLensSeam E Q false)
        (d8ActualStoppedLensSeam E Q true) :=
      Complex.continuous_im.continuousAt.eventually (Ioo_mem_nhds hY.1 hY.2)
    have hD (tip : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (E tip).ρ < ‖z-(E tip).chart.tip‖ :=
      (((continuous_id.sub continuous_const).norm).continuousAt).eventually (Ioi_mem_nhds (hDisk tip))
    filter_upwards [hY',hD false,hD true] with z hz hD₀ hD₁
    have hBoth (tip : Bool) : (E tip).ρ ≤ ‖z-(E tip).chart.tip‖ := by
      cases tip
      · exact hD₀.le
      · exact hD₁.le
    have hEq := d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ c ell hBoth
    rw [d8ActualStoppedOuterLensLabel_middle E Q F ρ χ (Ioo_subset_Icc_self hz)] at hEq
    exact hEq
  have hIm : ContinuousAt Complex.im w := Complex.continuous_im.continuousAt
  have hRe : ContinuousAt Complex.re w := Complex.continuous_re.continuousAt
  have hL' : ContinuousAt (G false ∘ Complex.im) w := hL.comp hIm
  have hR' : ContinuousAt (G true ∘ Complex.im) w := hR.comp hIm
  have hχ' : ContinuousAt (χ ∘ Complex.im) w := hχ.comp hIm
  have hWlabel : ∀ᶠ z in 𝓝[West] w, Y z = west := by
    have hSide : ∀ᶠ z in 𝓝[West] w, z ∈ West := self_mem_nhdsWithin
    cases right
    · filter_upwards [hSide] with z hz
      change z.re<G false z.im at hz
      simp only [Y,west,if_false,openedGraphLipRegion,if_pos (Or.inl hz),Bool.false_eq_true]
    · have h₁ : G false w.im < w.re := by rw [hAt]; exact hO₁.trans hO₂
      have h₂ : χ w.im < w.re := by rw [hAt]; exact hO₂
      have hNear₁ := hL'.tendsto.eventually_lt hRe.tendsto h₁
      have hNear₂ := hχ'.tendsto.eventually_lt hRe.tendsto h₂
      filter_upwards [hSide,hNear₁.filter_mono nhdsWithin_le_nhds,hNear₂.filter_mono nhdsWithin_le_nhds]
        with z hz h₁' h₂'
      change z.re<G true z.im at hz
      change G false z.im<z.re at h₁'
      change χ z.im<z.re at h₂'
      simp only [Y,west,if_true,openedGraphLipRegion,if_neg (not_lt_of_gt h₂'),
        if_neg (not_or.mpr ⟨not_lt_of_gt h₁',not_lt_of_gt hz⟩)]
  have hElabel : ∀ᶠ z in 𝓝[East] w, Y z = east := by
    have hSide : ∀ᶠ z in 𝓝[East] w, z ∈ East := self_mem_nhdsWithin
    cases right
    · have h₁ : w.re<G true w.im := by rw [hAt]; exact hO₁.trans hO₂
      have h₂ : w.re<χ w.im := by rw [hAt]; exact hO₁
      have hNear₁ := hRe.tendsto.eventually_lt hR'.tendsto h₁
      have hNear₂ := hRe.tendsto.eventually_lt hχ'.tendsto h₂
      filter_upwards [hSide,hNear₁.filter_mono nhdsWithin_le_nhds,hNear₂.filter_mono nhdsWithin_le_nhds]
        with z hz h₁' h₂'
      change G false z.im<z.re at hz
      change z.re<G true z.im at h₁'
      change z.re<χ z.im at h₂'
      simp only [Y,east,Bool.false_eq_true,if_false,openedGraphLipRegion,if_pos h₂',
        if_neg (not_or.mpr ⟨not_lt_of_gt hz,not_lt_of_gt h₁'⟩)]
    · filter_upwards [hSide] with z hz
      change G true z.im<z.re at hz
      simp only [Y,east,if_true,openedGraphLipRegion,if_pos (Or.inr hz)]
  have hW : (fun z => (Raw west z).ofLp j) =ᶠ[𝓝[West] w] (fun z => (H z).ofLp j) := by
    filter_upwards [hWlabel,hZ.filter_mono nhdsWithin_le_nhds] with z hz he
    rw [he,hz]
  have hE : (fun z => (Raw east z).ofLp j) =ᶠ[𝓝[East] w] (fun z => (H z).ofLp j) := by
    filter_upwards [hElabel,hZ.filter_mono nhdsWithin_le_nhds] with z hz he
    rw [he,hz]
  exact ⟨(((hCont j).1).tendsto.mono_left nhdsWithin_le_nhds).congr' hW,
    (((hCont j).2).tendsto.mono_left nhdsWithin_le_nhds).congr' hE⟩

end
end Nuttall.DeficitI
