import Nuttall.DeficitIActualNativeTurnAngularLabelPersistence
import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitICauchyFiniteFaceFlux
import Mathlib.MeasureTheory.Integral.IntegrableOn

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound LensEndpointAngles LensCommonCollar
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 1800000 in
/-- A literal compact horizontal turn slice is integrable even when
its actual angular selector jumps. Work with the three continuous
fixed-label H entries on this slice and two measurable predicate
sets in the same physical chart; no continuity of the selected
row at a contact is used. -/
theorem actual_mellin_native_turn_selected_horizontal_intervalIntegrable
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t)) (c : Fin p→ℂ)
    {a b u h R lam dTube δ Kmax ρ M L η B Gcap Xr s₀ s₁ y σ : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    {Q : LensCommonCollar.Scales} {A₀ : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ}
    (D : LensCommonCollar.Chart Q A₀ F F₁ F₂ Z Z₁ σ)
    (tipUpper right : Bool)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hsmall : 2*Q.c₁ ≤ Q.C₁)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hOrd : s₀ ≤ s₁)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell z : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
    let P := fun x : ℝ => (x:ℂ)+(y:ℂ)*I
    let raw := fun r w => physicalMellinLensRow r q p a b u h R lam d ε χ c ell w
      ᵥ* physicalMellinOuterModelInv a b d χ w
    (∀ x∈Icc s₀ s₁, P x∈Metric.closedBall A₀ Q.R ∧ F (P x)∈Complex.slitPlane ∧
      ‖F (P x)‖∈Icc (Q.C₁*ρ) (2*(Q.C₁*ρ))) →
    (∀ x∈Icc s₀ s₁, P x∉range (physicalMomentPoint a b χ) ∧ P x≠z ∧ 128 ≤ d*(P x).re) →
    dTube=d → 128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q t d)) →
    ∀ k : Fin 2, IntervalIntegrable (fun x =>
      raw (endpointTwoLipAngularRegion tipUpper θ (F (P x))) (P x) k/(P x-z)) volume s₀ s₁ := by
  intro ε d θ P raw hChart hPoint hdEq hBase hInt k
  classical
  let J := Icc s₀ s₁
  let f := fun r x => raw r (P x) k/(P x-z)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hP : Continuous P := Complex.continuous_ofReal.add continuous_const
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (s : ℝ) (hs : s∈Ioo (-b) b) : a<χ s := (HS.graph.graph_value s hs).1
  have hF : ContinuousOn (F ∘ P) J := by
    intro x hx
    have hAt : ContinuousAt F (P x) := ((D.forward (P x) (hChart x hx).1).1).continuousAt
    exact (hAt.comp hP.continuousAt).continuousWithinAt
  have hFixed (r : Option Bool) : ContinuousOn (f r) J := by
    have hS : ContinuousOn (fun x => raw r (P x) k) J := by
      intro x hx
      have hOff := (hPoint x hx).1
      have hCut : P x∉curvedCut b χ := by
        intro hxCut
        apply hOff
        rw [physicalMomentPoint_range_eq hEnds]
        exact Or.inl hxCut
      have hRaw : ContinuousAt (raw r) (P x) :=
        actual_mellin_outer_lip_fixed_label_H_continuousAt hq c t hX ell r
          hu hh hb hρ.le ha hb₂ hDegree hχ hEnds hRight hCut hOff HT HS hdEq hBase
          (hPoint x hx).2.2 hInt
      exact (((continuous_apply k).continuousAt.comp hRaw).comp hP.continuousAt).continuousWithinAt
    exact hS.div (hP.continuousOn.sub continuousOn_const)
      (fun x hx => sub_ne_zero.mpr (hPoint x hx).2.1)
  let arg := fun x : ℝ => (F (P x)).arg
  let cut := fun x : ℝ => θ (‖F (P x)‖^2)
  have hArg : ContinuousOn arg J := by
    intro x hx
    have hA : ContinuousAt Complex.arg ((F ∘ P) x) := Complex.continuousAt_arg (hChart x hx).2.1
    change ContinuousWithinAt (Complex.arg ∘ (F ∘ P)) J x
    exact hA.comp_continuousWithinAt (hF x hx)
  have hCut : ContinuousOn cut J := by
    intro x hx
    let r := ‖F (P x)‖
    have hc : 0<Q.C₁ := Q.c₁_pos.trans_le (by linarith only [hsmall,Q.c₁_pos])
    have Hr := (hChart x hx).2.2
    have hB : LensTransitionRange ρ Q.c₁ Q.C₁ r :=
      ⟨hρ,Q.c₁_pos,hc,hsmall,Hr.1,Hr.2⟩
    have hNorm : ‖lensTransition ρ Q.c₁ Q.C₁
        (LensPhysicalOrientation.endpointLensUpper tipUpper right) r‖=r :=
      lensPoint_norm r _ _ ((mul_pos hc hρ).le.trans Hr.1)
    have hAt : ContinuousAt θ (r^2) := by
      simpa only [hNorm] using (actual_lensTransition_arg_anchor hB tipUpper right).2.1
    have hInner : ContinuousWithinAt (fun s : ℝ => ‖F (P s)‖^2) J x :=
      ((hF.norm).pow 2) x hx
    have hAt' : ContinuousAt θ ((fun s : ℝ => ‖F (P s)‖^2) x) := hAt
    change ContinuousWithinAt (θ ∘ (fun s : ℝ => ‖F (P s)‖^2)) J x
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun s : ℝ => ‖F (P s)‖^2) (g := θ) (s := J) (x := x) hAt' hInner
  let arg₀ := J.piecewise arg (fun _ => (0:ℝ))
  let cut₀ := J.piecewise cut (fun _ => (0:ℝ))
  have hAm : Measurable arg₀ := hArg.measurable_piecewise continuousOn_const hJ
  have hCm : Measurable cut₀ := hCut.measurable_piecewise continuousOn_const hJ
  let Pos := {x : ℝ | cut₀ x < arg₀ x}
  let Neg := {x : ℝ | arg₀ x < -cut₀ x}
  have hPos : MeasurableSet Pos := measurableSet_lt hCm hAm
  have hNeg : MeasurableSet Neg := measurableSet_lt hAm hCm.neg
  let F₀ := fun r => J.indicator (f r)
  have hFi (r : Option Bool) : Integrable (F₀ r) volume :=
    ((hFixed r).integrableOn_Icc).integrable_indicator hJ
  let lower := Neg.piecewise (F₀ (some (!tipUpper))) (F₀ none)
  have hLi : Integrable lower volume :=
    Integrable.piecewise hNeg.nullMeasurableSet (hFi _).integrableOn (hFi _).integrableOn
  let sel := Pos.piecewise (F₀ (some tipUpper)) lower
  have hSi : Integrable sel volume :=
    Integrable.piecewise hPos.nullMeasurableSet (hFi _).integrableOn hLi.integrableOn
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hOrd).mpr
  refine (hSi.integrableOn : IntegrableOn sel (Ioc s₀ s₁) volume).congr_fun ?_ measurableSet_Ioc
  intro x hx'
  have hx : x∈J := Ioc_subset_Icc_self hx'
  have hArgEq : arg₀ x=arg x := if_pos hx
  have hCutEq : cut₀ x=cut x := if_pos hx
  have eq (r : Option Bool) : F₀ r x=f r x := indicator_of_mem hx _
  by_cases hp : cut x<arg x
  · have hP₀ : x∈Pos := by change cut₀ x<arg₀ x; rwa [hCutEq,hArgEq]
    simp only [sel,Set.piecewise,if_pos hP₀,eq]
    change f (some tipUpper) x=f (endpointTwoLipAngularRegion tipUpper θ (F (P x))) x
    have he : endpointTwoLipAngularRegion tipUpper θ (F (P x))=some tipUpper := if_pos hp
    rw [he]
  · have hP₀ : x∉Pos := by change ¬ cut₀ x<arg₀ x; rwa [hCutEq,hArgEq]
    by_cases hn : arg x< -cut x
    · have hN₀ : x∈Neg := by change arg₀ x< -cut₀ x; rwa [hCutEq,hArgEq]
      simp only [sel,lower,Set.piecewise,if_neg hP₀,if_pos hN₀,eq]
      change f (some (!tipUpper)) x=f (endpointTwoLipAngularRegion tipUpper θ (F (P x))) x
      have he : endpointTwoLipAngularRegion tipUpper θ (F (P x))=some (!tipUpper) := by
        unfold endpointTwoLipAngularRegion
        rw [if_neg hp,if_pos hn]
      rw [he]
    · have hN₀ : x∉Neg := by change ¬ arg₀ x< -cut₀ x; rwa [hCutEq,hArgEq]
      simp only [sel,lower,Set.piecewise,if_neg hP₀,if_neg hN₀,eq]
      change f none x=f (endpointTwoLipAngularRegion tipUpper θ (F (P x))) x
      have he : endpointTwoLipAngularRegion tipUpper θ (F (P x))=none := by
        unfold endpointTwoLipAngularRegion
        rw [if_neg hp,if_neg hn]
      rw [he]


set_option maxHeartbeats 1100000 in
/-- On the three true horizontal pieces, replace only the two
outside angular selections by the certified common native label.
The selected cap remains literal, including whichever branch was
chosen there. Endpoint/root values do not enter the flux by the
open-interval congruence lemma. -/
theorem actual_mellin_native_turn_horizontal_flux_split_at_two_contacts
    (tipUpper : Bool) (θ : ℝ→ℝ) (F : ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell z : ℂ) (k : Fin 2)
    (y s₀ l r s₁ : ℝ) (h₀ : s₀ ≤ l) (h₁ : l ≤ r) (h₂ : r ≤ s₁) (outside : Option Bool) :
    let raw := fun tag w => physicalMellinLensRow tag q p a b u h R lam d ε χ c ell w
      ᵥ* physicalMellinOuterModelInv a b d χ w
    let fh := fun tag w => raw tag w k/(w-z)
    let label := fun w => endpointTwoLipAngularRegion tipUpper θ (F w)
    let selected := fun w => fh (label w) w
    IntervalIntegrable (fun x => selected ((x:ℂ)+(y:ℂ)*I)) volume s₀ s₁ →
    (∀ x∈Ioo s₀ l, label ((x:ℂ)+(y:ℂ)*I)=outside) →
    (∀ x∈Ioo r s₁, label ((x:ℂ)+(y:ℂ)*I)=outside) →
    graphHorizontal selected y s₀ s₁ =
      graphHorizontal (fh outside) y s₀ l + graphHorizontal selected y l r +
        graphHorizontal (fh outside) y r s₁ := by
  intro raw fh label selected hInt hL hR
  let f := fun x : ℝ => selected ((x:ℂ)+(y:ℂ)*I)
  let g := fun x : ℝ => fh outside ((x:ℂ)+(y:ℂ)*I)
  change IntervalIntegrable f volume s₀ s₁ at hInt
  have hWide : s₀ ≤ s₁ := h₀.trans (h₁.trans h₂)
  have hIntL : IntervalIntegrable f volume s₀ l := hInt.mono_set (by
    rw [uIcc_of_le h₀,uIcc_of_le hWide]
    exact Icc_subset_Icc_right (h₁.trans h₂))
  have hIntM : IntervalIntegrable f volume l r := hInt.mono_set (by
    rw [uIcc_of_le h₁,uIcc_of_le hWide]
    exact Icc_subset_Icc h₀ h₂)
  have hIntR : IntervalIntegrable f volume r s₁ := hInt.mono_set (by
    rw [uIcc_of_le h₂,uIcc_of_le hWide]
    exact Icc_subset_Icc_left (h₀.trans h₁))
  have hEL : (∫ x in s₀..l, f x)=(∫ x in s₀..l, g x) := by
    apply intervalIntegral.integral_congr_Ioo_of_le h₀
    intro x hx
    change fh (label ((x:ℂ)+(y:ℂ)*I)) ((x:ℂ)+(y:ℂ)*I)=fh outside ((x:ℂ)+(y:ℂ)*I)
    rw [hL x hx]
  have hER : (∫ x in r..s₁, f x)=(∫ x in r..s₁, g x) := by
    apply intervalIntegral.integral_congr_Ioo_of_le h₂
    intro x hx
    change fh (label ((x:ℂ)+(y:ℂ)*I)) ((x:ℂ)+(y:ℂ)*I)=fh outside ((x:ℂ)+(y:ℂ)*I)
    rw [hR x hx]
  change (∫ x in s₀..s₁, f x) = (∫ x in s₀..l, g x) + (∫ x in l..r, f x) + (∫ x in r..s₁, g x)
  rw [← hEL,← hER,intervalIntegral.integral_add_adjacent_intervals hIntL hIntM,
    intervalIntegral.integral_add_adjacent_intervals (hIntL.trans hIntM) hIntR]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_native_turn_selected_horizontal_intervalIntegrable

#print axioms Nuttall.DeficitI.actual_mellin_native_turn_horizontal_flux_split_at_two_contacts
