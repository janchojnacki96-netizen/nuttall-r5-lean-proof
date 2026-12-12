import Nuttall.DeficitIActualStoppedEndpointOrdinarySortedAngularLabel
import Nuttall.DeficitICauchyActualStoppedHEndpointModelGerm
import Nuttall.DeficitIActualEndpointAngularEqualityRefinedStoppedSource

namespace Nuttall.DeficitI
open Complex Set Filter Metric LensCommonCollar LensPhysicalOrientation
open PhysicalPhaseAdapter LensEndpointAngles LensHorizontalOverlap
open scoped Topology
noncomputable section

set_option maxHeartbeats 2400000 in
/-- Actual ordinary west/east limits, without naming either bank by
a model angle or assigning a native probe by hand. This is the
existence receipt used by the completed-face and same-W flux chain. -/
theorem actual_stopped_endpoint_sorted_has_both_ordinary_banks
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool→ℂ→ℂ)
    (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip : Bool)
    {L : Bool→ℂ→ℂ} {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ z, F tip z=L tip (z-(E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    {l : ℂ} (hl : ‖l‖<Q.S)
    (hBand : if tip then d8ActualStoppedLensSeam E Q true<((D tip).Z l).im
             else ((D tip).Z l).im<d8ActualStoppedLensSeam E Q false)
    (hOut : ∀ e, (E e).ρ<‖(D tip).Z l-(E e).chart.tip‖)
    {m : ℕ} (X : Fin m→ℝ→ℝ) (i : Fin m) {lo hi : ℝ}
    (hY : ((D tip).Z l).im∈Ioo lo hi)
    (hX : ((D tip).Z l).re=X i ((D tip).Z l).im)
    (hCont : ∀ j, ContinuousOn (X j) (Ioo lo hi))
    (hOrd : ∀ t∈Ioo lo hi, StrictMono (fun j => X j t))
    (U : Set ℂ) (hU : U∈𝓝 ((D tip).Z l))
    :
    let w := (D tip).Z l
    let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
    let carrier := ⋃ z, d8AugmentedHeightParentCarrier E MM RR D Q.C₁ b χ z
    let side := fun west : Bool => {z : ℂ | if west then z.re<X i z.im else X i z.im<z.re}
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    (∀ z∈U, ContinuousAt (fun v => (F tip v).arg) z ∧
            ContinuousAt (fun v => θ (‖F tip v‖^2)) z) →
    (∀ z∈U, ∀ right : Bool,
      (F tip z).arg=endpointSignedLipAngle tip right θ (‖F tip z‖^2) → z∈carrier) →
    (∀ label : Option Bool, ∀ j : Fin 2, ContinuousAt
      (fun z => (d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell label z).ofLp j) w) →
    ∀ k : Bool, ∃ value : D8Row, ∀ j : Fin 2, Tendsto (fun z => (H z).ofLp j)
      (𝓝[side k] w) (𝓝 (value.ofLp j)) := by
  intro w θ carrier side H hFib hAna hZero hRaw k
  have hActual := d8ActualStoppedH_eventually_eq_endpointRaw_of_inverseModel E Q F F₁ F₂
    n p a b u h R lam d ε ρ χ c ell tip (D tip) C hF hOrder hl hBand hOut
  obtain ⟨label,hLabelS⟩ := actual_stopped_endpoint_angular_label_exists_on_strict_sorted_side
    E Q F MM RR D Q.C₁ b ρ χ tip k X i hY hX hCont hOrd U hU hFib hAna hZero
  let Raw := d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell label
  refine ⟨Raw w,fun j => ?_⟩
  have hEq : (fun z => (Raw z).ofLp j) =ᶠ[𝓝[side k] w] (fun z => (H z).ofLp j) := by
    filter_upwards [hActual.filter_mono (nhdsWithin_le_nhds (s:=side k)),hLabelS] with z hz hzL
    change H z = d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
      (endpointTwoLipAngularRegion tip θ (F tip z)) z at hz
    rw [hzL] at hz
    exact (congrArg (fun v : D8Row => v.ofLp j) hz).symm
  exact ((hRaw label j).tendsto.mono_left nhdsWithin_le_nhds).congr' hEq

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_endpoint_sorted_has_both_ordinary_banks
