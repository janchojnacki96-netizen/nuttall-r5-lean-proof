import Nuttall.DeficitIPhysicalHeightGraphStrictSideConnected
import Nuttall.DeficitIActualAugmentedSortedEdgeIsolation
import Nuttall.DeficitIActualEndpointAngularEqualityNativeLip
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set Filter LensCommonCollar LensPhysicalOrientation
open PhysicalPhaseAdapter LensEndpointAngles
open scoped Topology
noncomputable section

/-- Each actual strict sorted side has an ordinary fixed angular label.
Existence does not require naming a native probe; normal sequences
can subsequently identify the completed trace. -/
theorem actual_stopped_endpoint_angular_label_exists_on_strict_sorted_side
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b ρ : ℝ) (χ : ℝ → ℝ) (tip west : Bool)
    {m : ℕ} (X : Fin m → ℝ → ℝ) (i : Fin m)
    {lo hi : ℝ} {w : ℂ} (hy : w.im∈Ioo lo hi) (hw : w.re=X i w.im)
    (hCont : ∀ j, ContinuousOn (X j) (Ioo lo hi))
    (hOrder : ∀ y∈Ioo lo hi, StrictMono (fun j => X j y))
    (U : Set ℂ) (hU : U∈𝓝 w) :
    let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
    let carrier := ⋃ p, d8AugmentedHeightParentCarrier E M R D C₁ b χ p
    let side := {z : ℂ | if west then z.re<X i z.im else X i z.im<z.re}
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    (∀ z∈U, ContinuousAt (fun w => (F tip w).arg) z ∧
          ContinuousAt (fun w => θ (‖F tip w‖^2)) z) →
    (∀ z∈U, ∀ right : Bool,
      (F tip z).arg=endpointSignedLipAngle tip right θ (‖F tip z‖^2) → z∈carrier) →
    ∃ label : Option Bool, ∀ᶠ z in 𝓝[side] w,
      endpointTwoLipAngularRegion tip θ (F tip z)=label := by
  intro θ carrier side hFib hAnal hZero
  have hIso := actual_augmented_sorted_height_edge_locally_isolated
    E M R D C₁ b χ X i hy hw hCont hOrder hFib
  let U' := U ∩ {z : ℂ | z.im∈Ioo lo hi ∧ (z∈carrier → z.re=X i z.im)}
  have hU' : U' ∈ 𝓝 w := inter_mem hU hIso
  obtain ⟨J,hJC,hJ,hJN⟩ :=
    physical_height_graph_strict_side_has_preconnected_nhdsWithin (X i) (hCont i) hy hw U' hU' west
  have hOff (z : ℂ) (hz : z∈J) : z∉carrier := by
    intro hc
    have hEq := (hJ hz).1.2.2 hc
    have hs := (hJ hz).2
    change (if west then z.re<X i z.im else X i z.im<z.re) at hs
    rw [hEq] at hs
    cases west <;> exact (lt_irrefl _) hs
  have hTop (z : ℂ) (hz : z∈J) : (F tip z).arg ≠ θ (‖F tip z‖^2) := by
    intro he
    apply hOff z hz
    apply hZero z (hJ hz).1.1 (!tip)
    simpa only [endpointSignedLipAngle,show endpointLensUpper tip (!tip)=true by cases tip <;> rfl,if_true] using he
  have hBot (z : ℂ) (hz : z∈J) : (F tip z).arg ≠ -θ (‖F tip z‖^2) := by
    intro he
    apply hOff z hz
    apply hZero z (hJ hz).1.1 tip
    simpa only [endpointSignedLipAngle,show endpointLensUpper tip tip=false by cases tip <;> rfl,
      Bool.false_eq_true,if_false] using he
  let upperGap := fun z : ℂ => θ (‖F tip z‖^2)-(F tip z).arg
  let lowerGap := fun z : ℂ => (F tip z).arg+θ (‖F tip z‖^2)
  have hTopC : ContinuousOn upperGap J := fun z hz =>
    (((hAnal z (hJ hz).1.1).2).sub (hAnal z (hJ hz).1.1).1).continuousWithinAt
  have hBotC : ContinuousOn lowerGap J := fun z hz =>
    (((hAnal z (hJ hz).1.1).1).add (hAnal z (hJ hz).1.1).2).continuousWithinAt
  have hTopN (z : ℂ) (hz : z∈J) : upperGap z ≠ 0 :=
    sub_ne_zero.mpr (hTop z hz).symm
  have hBotN (z : ℂ) (hz : z∈J) : lowerGap z ≠ 0 := by
    intro he
    apply hBot z hz
    change (F tip z).arg+θ (‖F tip z‖^2)=0 at he
    linarith only [he]
  have hSign (g : ℂ→ℝ) (hc : ContinuousOn g J) (hn : ∀ z∈J, g z≠0)
      (z₁ z₂ : ℂ) (h₁ : z₁∈J) (h₂ : z₂∈J) : g z₁<0 ↔ g z₂<0 := by
    have hOne (p q : ℂ) (hp : p∈J) (hq : q∈J) (h : g p<0) : g q<0 := by
      by_contra! he
      obtain ⟨z,hz,h0⟩ := hJC.intermediate_value hp hq hc (show (0:ℝ)∈Icc (g p) (g q) from ⟨h.le,he⟩)
      exact hn z hz h0
    exact ⟨hOne z₁ z₂ h₁ h₂,hOne z₂ z₁ h₂ h₁⟩
  by_cases hJne : J.Nonempty
  · obtain ⟨t,ht⟩ := hJne
    refine ⟨endpointTwoLipAngularRegion tip θ (F tip t),?_⟩
    filter_upwards [hJN] with z hz
    have hp : θ (‖F tip z‖^2)<(F tip z).arg ↔ θ (‖F tip t‖^2)<(F tip t).arg := by
      simpa only [upperGap,sub_neg] using hSign upperGap hTopC hTopN z t hz ht
    have hm : (F tip z).arg < -θ (‖F tip z‖^2) ↔ (F tip t).arg < -θ (‖F tip t‖^2) := by
      have hEq (v : ℂ) : lowerGap v<0 ↔ (F tip v).arg < -θ (‖F tip v‖^2) := by
        change (F tip v).arg+θ (‖F tip v‖^2)<0 ↔ _
        constructor <;> intro h <;> linarith
      simpa only [hEq] using hSign lowerGap hBotC hBotN z t hz ht
    unfold endpointTwoLipAngularRegion
    by_cases he : θ (‖F tip z‖^2)<(F tip z).arg
    · simp only [if_pos he,if_pos (hp.mp he)]
    · have hn : ¬ θ (‖F tip t‖^2)<(F tip t).arg :=
        fun hh => he (hp.mpr hh)
      by_cases hv : (F tip z).arg < -θ (‖F tip z‖^2)
      · simp only [if_neg he,if_neg hn,if_pos hv,if_pos (hm.mp hv)]
      · have hn' : ¬ (F tip t).arg < -θ (‖F tip t‖^2) :=
          fun hh => hv (hm.mpr hh)
        simp only [if_neg he,if_neg hn,if_neg hv,if_neg hn']

  · have hJevt : ∀ᶠ z in 𝓝[side] w, z∈J := hJN
    refine ⟨none,?_⟩
    filter_upwards [hJevt] with z hz
    exact (hJne ⟨z,hz⟩).elim

theorem actual_stopped_endpoint_angular_label_on_strict_sorted_side
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b ρ : ℝ) (χ : ℝ → ℝ) (tip west : Bool)
    {m : ℕ} (X : Fin m → ℝ → ℝ) (i : Fin m)
    {lo hi : ℝ} {w : ℂ} (hy : w.im∈Ioo lo hi) (hw : w.re=X i w.im)
    (hCont : ∀ j, ContinuousOn (X j) (Ioo lo hi))
    (hOrder : ∀ y∈Ioo lo hi, StrictMono (fun j => X j y))
    (U : Set ℂ) (hU : U∈𝓝 w)
    (normal : ℝ → ℂ) (label : Option Bool) :
    let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
    let carrier := ⋃ p, d8AugmentedHeightParentCarrier E M R D C₁ b χ p
    let side := {z : ℂ | if west then z.re<X i z.im else X i z.im<z.re}
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    (∀ z∈U, ContinuousAt (fun w => (F tip w).arg) z ∧
          ContinuousAt (fun w => θ (‖F tip w‖^2)) z) →
    (∀ z∈U, ∀ right : Bool,
      (F tip z).arg=endpointSignedLipAngle tip right θ (‖F tip z‖^2) → z∈carrier) →
    Tendsto normal (𝓝[>] (0:ℝ)) (𝓝[side] w) →
    (∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), endpointTwoLipAngularRegion tip θ (F tip (normal t))=label) →
    ∀ᶠ z in 𝓝[side] w, endpointTwoLipAngularRegion tip θ (F tip z)=label := by
  intro θ carrier side hFib hAnal hZero hN hLab
  obtain ⟨label',hLab'⟩ := actual_stopped_endpoint_angular_label_exists_on_strict_sorted_side
    E Q F M R D C₁ b ρ χ tip west X i hy hw hCont hOrder U hU hFib hAnal hZero
  obtain ⟨t,ht₁,ht₂⟩ := ((hN.eventually hLab').and hLab).exists
  have hEq : label'=label := ht₁.symm.trans ht₂
  exact hEq ▸ hLab'


/-- Turn the actual ordinary endpoint profile label into the full
ordinary sorted-face H bank, using the exact raw endpoint row and its
continuous fixed-label germ.  This applies to collar/turn/parallel
without reselecting the gauge or coefficient. -/
theorem actual_stopped_H_endpoint_ordinary_graph_bank_of_profile_label
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (tip west : Bool) (X : ℝ → ℝ) {w : ℂ} (label : Option Bool)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true) :
    let side := {z : ℂ | if west then z.re < X z.im else X z.im < z.re}
    let Rw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell label
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    (∀ᶠ z in 𝓝 w,
      (∀ s : Bool, (E s).ρ ≤ ‖z-(E s).chart.tip‖) ∧
      (if tip then d8ActualStoppedLensSeam E Q true < z.im else
        z.im < d8ActualStoppedLensSeam E Q false) ∧
      d8ActualStoppedEndpointChartRegion E Q F tip z) →
    (∀ᶠ z in 𝓝[side] w,
      endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z)=label) →
    (∀ j : Fin 2, ContinuousAt (fun z => (Rw z).ofLp j) w) →
    ∀ j : Fin 2, Tendsto (fun z => (H z).ofLp j) (𝓝[side] w) (𝓝 ((Rw w).ofLp j)) := by
  intro side Rw H hGuard hLabel hCont j
  have hAt : (fun z => (Rw z).ofLp j) =ᶠ[𝓝[side] w] (fun z => (H z).ofLp j) := by
    filter_upwards [hGuard.filter_mono (nhdsWithin_le_nhds (s:=side)),hLabel] with z hg hl
    have hEq := d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ c ell hg.1
    rw [d8ActualStoppedOuterLensLabel_endpoint E Q F ρ χ tip hOrder hg.2.1 hg.2.2,hl] at hEq
    exact congrArg (fun v : D8Row => v.ofLp j) hEq.symm
  exact ((hCont j).tendsto.mono_left nhdsWithin_le_nhds).congr' hAt

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_endpoint_angular_label_exists_on_strict_sorted_side
