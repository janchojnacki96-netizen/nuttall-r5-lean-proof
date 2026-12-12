import Nuttall.DeficitIActualSortedStrictFaceAvoidsInternalOblique
import Nuttall.DeficitICauchyActualStoppedHUpperObliqueCommonGerm
import Nuttall.DeficitICauchyActualStoppedHLowerObliqueCommonGerm

namespace Nuttall.DeficitI
open Complex Set Filter Metric LensCommonCollar TruncatedDeformation
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 2100000 in
/-- Both ordinary sorted face sides of the same actual artificial
oblique have one stopped-H value. Each nearby point may choose its
own strict model sector: the checked upper/lower germ agrees with
both, so no unproved angular-side incidence or sign is required. -/
theorem actual_stopped_H_sorted_oblique_common_ordinary
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ) (tip bank : Bool)
    {m : ℕ} (X : Fin m → ℝ → ℝ) (i : Fin m)
    {lo hi : ℝ} {w : ℂ} (hy : w.im∈Ioo lo hi) (hw : w.re=X i w.im)
    (hCont : ∀ j, ContinuousOn (X j) (Ioo lo hi))
    (hOrder : ∀ y∈Ioo lo hi, StrictMono (fun j => X j y))
    (hdhi : 0<dhi tip) (hC : 2*dhi tip≤C₁)
    (hR : (E tip).ρ ≤ r tip) (hS : 0≤S tip) :
    let carrier := ⋃ j, d8AugmentedHeightParentCarrier E M R D C₁ b χ j
    let side := fun west : Bool => {z : ℂ | if west then z.re<X i z.im else X i z.im<z.re}
    let H := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell
    let test := if tip then bank else !bank
    let model := fun z => if tip then F tip z else conj (F tip z)
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    (∀ᶠ z in 𝓝 w, z∈closedBall (E tip).chart.tip (E tip).ρ ∧
      F tip z ∈ closedBall (0:ℂ) (S tip) ∧ F tip z=L tip (z-(E tip).chart.tip)) →
    ContinuousAt (fun z => (F tip z).arg) w →
    (F tip w).arg = (if bank then 2*Real.pi/3 else -(2*Real.pi/3)) →
    ∀ (J : ℂ → Fin 2 → ℂ) (k : Fin 2),
    ContinuousAt (fun z => J z k) w →
    (∀ᶠ z in 𝓝 w, ∀ u : Bool, physicalUpperObliqueOpenSide test u (model z) → (H z).ofLp=J z) →
    ∀ west : Bool, Tendsto (fun z => (H z).ofLp k) (𝓝[side west] w) (𝓝 (J w k)) := by
  intro carrier side H test model hFib hGuard hContArg hAngle J k hJC hJ west
  have hNotPi : (F tip w).arg ≠ Real.pi := by
    intro hpi
    rw [hpi] at hAngle
    cases bank <;> simp only [Bool.false_eq_true,if_false,if_true] at hAngle <;>
      linarith only [hAngle,Real.pi_pos]
  have hPi : ∀ᶠ z in 𝓝 w, (F tip z).arg ≠ Real.pi :=
    hContArg.tendsto.eventually (isOpen_compl_singleton.mem_nhds hNotPi)
  have hOff := actual_sorted_strict_face_eventually_avoids_chart_oblique E F M R D C₁ b χ
    tip bank west X i hy hw hCont hOrder hdhi hC hR hS hFib hGuard
  have hAgree : (fun z => J z k) =ᶠ[𝓝[side west] w] (fun z => (H z).ofLp k) := by
    filter_upwards [hOff,hPi.filter_mono (nhdsWithin_le_nhds (s:=side west)),
      hJ.filter_mono (nhdsWithin_le_nhds (s:=side west))] with z hz hp hG
    have hn : (model z).arg ≠ (if test then 2*Real.pi/3 else -(2*Real.pi/3)) := by
      cases tip
      · change (conj (F false z)).arg ≠ (if !bank then 2*Real.pi/3 else -(2*Real.pi/3))
        rw [Complex.arg_conj,if_neg hp]
        cases bank <;> simp only [Bool.not_false,Bool.not_true,
          Bool.false_eq_true,if_false,if_true] at hz ⊢
        · intro he
          exact hz (by linarith only [he])
        · intro he
          exact hz (by linarith only [he])
      · exact hz
    rcases lt_or_gt_of_ne hn with hA|hB
    · have hv : physicalUpperObliqueOpenSide test true (model z) := by
        cases ht : test <;> simp_all [physicalUpperObliqueOpenSide]
      exact (congrFun (hG true hv) k).symm
    · have hv : physicalUpperObliqueOpenSide test false (model z) := by
        cases ht : test <;> simp_all [physicalUpperObliqueOpenSide]
      exact (congrFun (hG false hv) k).symm
  exact (hJC.tendsto.mono_left nhdsWithin_le_nhds).congr' hAgree

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_sorted_oblique_common_ordinary
