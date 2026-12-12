import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyPhysicalTrimmedFaceCompletion

namespace Nuttall.DeficitI
open Complex Set Filter LensCommonCollar TruncatedDeformation
open scoped Topology
noncomputable section

set_option maxHeartbeats 1950000 in
/-- Complete one trimmed actual sorted face using ordinary banks only
on its incident graph edges. All other closed-face points, including
interiors of the two horizontal trims, use the same literal H analytic
off the augmented carrier. No value of H at an artificial seam is used. -/
theorem actual_stopped_H_sorted_face_completion
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ) (j : Fin 2)
    {n : ℕ} (X X₁ : Fin (n+1) → ℝ → ℝ) (i : Fin n)
    {lo hi α β : ℝ} (hα : lo < α) (hαβ : α < β) (hβ : β < hi) :
    let carrier := ⋃ k, d8AugmentedHeightParentCarrier E M R D C₁ b χ k
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell z).ofLp j
    let Face := physicalHorizontalStripFace X α β i
    let Closed := physicalClosedHorizontalStripFace X α β i
    (∀ y∈Ioo lo hi, StrictMono (fun e => X e y)) →
    (∀ e y, y∈Ioo lo hi → HasDerivAt (X e) (X₁ e y) y) →
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ e, z.re=X e z.im) →
    (∀ z, z.im∈Ioo lo hi → z∉carrier → AnalyticAt ℂ H z) →
    (∀ y∈Icc α β, ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | X i.castSucc z.im < z.re}] (cartPoint (X i.castSucc y) y)) (𝓝 v)) →
    (∀ y∈Icc α β, ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re < X i.succ z.im}] (cartPoint (X i.succ y) y)) (𝓝 v)) →
    let G := extendFrom Face H
    ContinuousOn G Closed ∧ EqOn G H Face ∧ DifferentiableOn ℂ G Face ∧
    EqOn G H {z ∈ Closed | X i.castSucc z.im < z.re ∧ z.re < X i.succ z.im} := by
  intro carrier H Face Closed hOrd hDX hFibre hAnalytic hLeft hRight G
  have hY (y : ℝ) (hy : y ∈ Icc α β) : y ∈ Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hWidth (y : ℝ) (hy : y∈Icc α β) : X i.castSucc y < X i.succ y := by
    apply hOrd y (hY y hy)
    change i.val < i.val+1
    omega
  have hGap {z : ℂ} (hy : z.im∈Ioo lo hi)
      (hl : X i.castSucc z.im<z.re) (hr : z.re<X i.succ z.im) : z ∉ carrier := by
    intro hz
    obtain ⟨e,he⟩ := hFibre z hz hy
    by_cases hel : e ≤ i.castSucc
    · exact (not_le_of_gt (he ▸ hl)) ((hOrd z.im hy).monotone hel)
    · have her : i.succ ≤ e := by
        have hh : i.castSucc < e := lt_of_not_ge hel
        change i.val < e.val at hh
        change i.val+1 ≤ e.val
        omega
      rw [he] at hr
      exact (not_le_of_gt hr) ((hOrd z.im hy).monotone her)
  have hFanalytic (z : ℂ) (hz : z∈Face) : AnalyticAt ℂ H z := by
    have hZ := hY z.im (Ioo_subset_Icc_self hz.1)
    exact hAnalytic z hZ (hGap hZ hz.2.1 hz.2.2)
  have hCont : ContinuousOn H Face :=
    fun z hz => (hFanalytic z hz).continuousAt.continuousWithinAt
  have hTrace (z : ℂ) (hz : z∈Closed) :
      ∃ v, Tendsto H (𝓝[Face] z) (𝓝 v) := by
    by_cases hl : X i.castSucc z.im = z.re
    · obtain ⟨v,hv⟩ := hLeft z.im hz.1
      have he : cartPoint (X i.castSucc z.im) z.im = z :=
        Complex.ext ((cartPoint_re _ _).trans hl) (cartPoint_im _ _)
      rw [he] at hv
      exact ⟨v,hv.mono_left (nhdsWithin_mono _ (fun _ ht => ht.2.1))⟩
    by_cases hr : z.re = X i.succ z.im
    · obtain ⟨v,hv⟩ := hRight z.im hz.1
      have he : cartPoint (X i.succ z.im) z.im = z :=
        Complex.ext ((cartPoint_re _ _).trans hr.symm) (cartPoint_im _ _)
      rw [he] at hv
      exact ⟨v,hv.mono_left (nhdsWithin_mono _ (fun _ ht => ht.2.2))⟩
    have hZ := hY z.im hz.1
    have hA := hAnalytic z hZ (hGap hZ (lt_of_le_of_ne hz.2.1 hl) (lt_of_le_of_ne hz.2.2 hr))
    exact ⟨H z,hA.continuousAt.continuousWithinAt⟩
  obtain ⟨hExt,hEq⟩ := physical_closed_band_face_continuous_completion X hαβ i
    (fun y hy => (hDX i.castSucc y (hY y hy)).continuousAt.continuousWithinAt)
    (fun y hy => (hDX i.succ y (hY y hy)).continuousAt.continuousWithinAt)
    hWidth H hCont hTrace
  refine ⟨hExt,hEq,?_,?_⟩
  · have hDiff : DifferentiableOn ℂ H Face :=
      fun z hz => (hFanalytic z hz).differentiableAt.differentiableWithinAt
    exact hDiff.congr hEq
  · intro z hz
    have hCl := physical_closed_band_face_subset_closure X hαβ i
      (fun y hy => (hDX i.castSucc y (hY y hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hDX i.succ y (hY y hy)).continuousAt.continuousWithinAt) hWidth hz.1
    have hZ := hY z.im hz.1.1
    have hA := hAnalytic z hZ (hGap hZ hz.2.1 hz.2.2)
    exact extendFrom_eq hCl hA.continuousAt.continuousWithinAt

end
end Nuttall.DeficitI
