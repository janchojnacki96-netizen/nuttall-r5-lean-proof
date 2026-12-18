import Nuttall.DeficitIIFirstModeRealOpenedExteriorAnalytic
import Nuttall.DeficitIIFirstModeOldKOuterCancellation

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot
open Complex Set Filter MeasureTheory
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow
open scoped Topology
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Each opened central panel has an analytic interior and ordinary
limits on its entire closed panel. At the old cut the limit is the
one from the exact first-mode jump, including at the real level. -/
theorem firstMode_opened_central_panel_analytic_and_ordinary_limits
    {q p : ℕ} {a b u h R lam d ε Xr L η B G ρ α β : ℝ} {χ χ₂ : ℝ → ℝ}
    {U W : Set ℂ}
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hCross : 0 < χ 0-ρ) (haPhys : a = u-h)
    (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hR : 2/R = 1+ε*(Real.log u+1-(9/4-2*Real.log 2)))
    (hρ : 0 < ρ) (hY : Icc α β ⊆ Ioo (-b) b)
    (hLeft : ∀ y ∈ Icc α β, a ≤ χ y-ρ)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U (firstModeLogDomain d) W)
    (hDX : ∀ s ∈ Ioo (-b) b, HasDerivAt χ (deriv χ s) s)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ s ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ s) s)
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hDom : ∀ z : ℂ, z.im ∈ Icc α β → χ z.im-ρ ≤ z.re → z.re ≤ χ z.im+ρ →
      z ∈ firstModeLogDomain d) (right : Bool) (j : Fin 2) :
    let ell := upperVerticalGConstant a u h R lam ε
    let l := fun y => if right then χ y else χ y-ρ
    let r := fun y => if right then χ y+ρ else χ y
    let S := {z : ℂ | z.im ∈ Ioo α β ∧ z.re ∈ Ioo (l z.im) (r z.im)}
    let Z := {z : ℂ | z.im ∈ Icc α β ∧ z.re ∈ Icc (l z.im) (r z.im)}
    let f := fun z => (firstModeLipRawRow q p a b u h R lam d ε χ c ell (some (!right)) z).ofLp j
    AnalyticOnNhd ℂ f S ∧ ∀ z ∈ Z, ∃ v, Tendsto f (𝓝[S] z) (𝓝 v) := by
  intro ell l r S Z f
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hA (z : ℂ) (hz : z ∈ Z) (hNe : z.re ≠ χ z.im) : AnalyticAt ℂ f z := by
    have hYz := hY hz.1
    have hOff : z ∉ range (physicalMomentPoint a b χ) := by
      rw [physicalMomentPoint_range_eq hEnds]
      rintro (he|he)
      · exact hNe he.2
      · rcases he.2 with he|he
        · exact (not_le_of_gt hYz.1) he
        · exact (not_le_of_gt hYz.2) he
    have hLo : χ z.im-ρ ≤ z.re := by
      have hl := hz.2.1
      cases right
      · exact hl
      · exact (sub_le_self _ hρ.le).trans hl
    have hHi : z.re ≤ χ z.im+ρ := by
      have hr := hz.2.2
      cases right
      · exact hr.trans (le_add_of_nonneg_right hρ.le)
      · exact hr
    have hzDom := hDom z hz.1 hLo hHi
    by_cases h0 : z.im = 0
    · exact firstMode_lipRawRow_open_analyticAt_real (R:=R) (lam:=lam) (ε:=ε)
        hu hh hd (by linarith only [hCross,hρ]) haPhys hb₂ hDegree HS c ell hI h0 hOff
        (hCross.trans_le (by simpa only [h0] using hLo)) hzDom (!right) j
    · exact firstModeLipRawRow_analyticAt_signed (h:=h) (R:=R) (lam:=lam) (ε:=ε)
        HS hd hu c ell (some (!right)) hI hOff h0 (Or.inr hzDom) j
  have hSZ : S ⊆ Z := fun _ hz => ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  refine ⟨?_,?_⟩
  · intro z hz
    refine hA z (hSZ hz) ?_
    have hl := hz.2.1
    have hr := hz.2.2
    cases right
    · exact ne_of_lt hr
    · exact ne_of_gt hl
  · intro z hz
    by_cases hNe : z.re = χ z.im
    · have hEq : z = cartPoint (χ z.im) z.im := by
        apply Complex.ext
        · rwa [cartPoint_re]
        · rw [cartPoint_im]
      have hYz := hY hz.1
      have hOpened := firstMode_K_opened_row_ordinary_core_jump
        (q:=q) (ε:=ε) (V:=firstModeLogDomain d) c HS hu hh hd haPhys hb₂
        hDegree hR hDX hDC hD₂ hI hYz
      obtain ⟨v,hW,hE⟩ := firstMode_K_outer_raw_common_banks
        (q:=q) (ε:=ε) (V:=firstModeLogDomain d) c ell HS hYz hOpened
      refine ⟨v j,?_⟩
      cases right
      · have hSub : S ⊆ betweenCuts a b χ := by
          intro w hw
          exact ⟨hY (Ioo_subset_Icc_self hw.1),
            lt_of_le_of_lt (hLeft w.im (Ioo_subset_Icc_self hw.1)) hw.2.1,hw.2.2⟩
        have hFilter : 𝓝[S] z ≤ 𝓝[betweenCuts a b χ] (cartPoint (χ z.im) z.im) := by
          rw [←hEq]
          exact nhdsWithin_mono _ hSub
        exact ((tendsto_pi_nhds.mp hW) j).mono_left hFilter
      · have hSub : S ⊆ rightPatch a b χ := by
          intro w hw
          exact ⟨hY (Ioo_subset_Icc_self hw.1),
            ((HS.graph.graph_value w.im (hY (Ioo_subset_Icc_self hw.1))).1).trans hw.2.1,hw.2.1⟩
        have hFilter : 𝓝[S] z ≤ 𝓝[rightPatch a b χ] (cartPoint (χ z.im) z.im) := by
          rw [←hEq]
          exact nhdsWithin_mono _ hSub
        exact ((tendsto_pi_nhds.mp hE) j).mono_left hFilter
    · exact ⟨f z,(hA z hz hNe).continuousAt.continuousWithinAt⟩

end
end Nuttall.DeficitII
