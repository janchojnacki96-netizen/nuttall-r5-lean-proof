import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIMellinActualOuterLipHContinuity

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound LensCommonCollar LensEndpointAngles
open scoped Matrix Topology
noncomputable section

/-- The literal turn profile has positive angular separation everywhere
in the actual annulus, not only where a point is on the model turn. -/
theorem actualStoppedTurnAngleAtSq_pos {ρ c₁ C₁ : ℝ} {l : ℂ}
    (B : LensTransitionRange ρ c₁ C₁ ‖l‖) :
    0 < lensTurnAngleAtSq ρ c₁ C₁ (‖l‖^2) := by
  have hr : 0 < ‖l‖ := (mul_pos B.hC B.hρ).trans_le B.hlo
  have hCut := (lensCutoff_bounds ρ C₁ ‖l‖ (mul_pos B.hC B.hρ)).1
  have hB := lensBlend_bounds ρ c₁ C₁ ‖l‖ (lensCutoff ρ C₁ ‖l‖)
    B.hρ B.hc B.hC B.hsmall B.hlo hCut.1 hCut.2
  rw [lensTurnAngleAtSq, Real.sqrt_sq hr.le]
  have hUpper : lensAlpha ρ c₁ C₁ ‖l‖ ≤ Real.pi/3 := hB.2.2
  linarith only [hUpper,Real.pi_pos]


/-- Which open side of the two genuine endpoint angular banks is
used for the selected exterior face. The middle sector has two
strict inequalities so its boundary values are not prescribed
by arbitrary endpoint comparisons in the total selector. -/
def actualStoppedTurnStrictAngularFace (tip : Bool) (tag : Option Bool)
    (θ : ℝ→ℝ) (l : ℂ) : Prop :=
  match tag with
  | none => -θ (‖l‖^2) < l.arg ∧ l.arg < θ (‖l‖^2)
  | some side => if side = tip then θ (‖l‖^2) < l.arg else l.arg < -θ (‖l‖^2)

theorem actualStoppedTurnStrictAngularFace_label
    {tip : Bool} {tag : Option Bool} {θ : ℝ→ℝ} {l : ℂ}
    (hθ : 0 ≤ θ (‖l‖^2)) (h : actualStoppedTurnStrictAngularFace tip tag θ l) :
    endpointTwoLipAngularRegion tip θ l = tag := by
  cases tag with
  | none =>
    have H : -θ (‖l‖^2) < l.arg ∧ l.arg < θ (‖l‖^2) := h
    simp only [endpointTwoLipAngularRegion, if_neg (not_lt_of_gt H.2), if_neg (not_lt_of_gt H.1)]
  | some side =>
    by_cases hSide : side=tip
    · subst side
      have H : θ (‖l‖^2) < l.arg := by simpa [actualStoppedTurnStrictAngularFace] using h
      simp only [endpointTwoLipAngularRegion, if_pos H]
    · have H : l.arg < -θ (‖l‖^2) := by simpa only [actualStoppedTurnStrictAngularFace, if_neg hSide] using h
      have hnot : ¬ θ (‖l‖^2) < l.arg := by linarith only [hθ,H]
      have heq : (!tip)=side := by cases tip <;> cases side <;> simp_all
      simp only [endpointTwoLipAngularRegion, if_neg hnot, if_pos H, heq]

set_option maxHeartbeats 1000000 in
/-- Actual one-face continuous values up to the two changed angular
banks in a strict OUTSIDE-ring chart. At a boundary angle we take the
extension from the chosen physical face, not the arbitrary value of
the total stopped selector there. No separate same-H gate is assumed. -/
theorem actual_stopped_H_exterior_turn_strict_face_continuous_completion
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ)) (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ}
    {U V W K : Set ℂ}
    (hu : 0 < u) (hh : 0 < h) (hb : 0 < b) (hρ : 0 ≤ ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hqdeg : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (tip : Bool) (ell : ℂ) (tag : Option Bool)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hKoff : ∀ z∈K, z∉range (physicalMomentPoint a b χ))
    (hKgeo : ∀ z∈K,
      (∀ t : Bool, (E t).ρ ≤ ‖z-(E t).chart.tip‖) ∧
      (if tip then d8ActualStoppedLensSeam E Q true < z.im
              else z.im < d8ActualStoppedLensSeam E Q false) ∧
      d8ActualStoppedEndpointChartRegion E Q F tip z) :
    let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let Htag := fun z : ℂ => physicalMellinLensRow tag q p a b u h R lam d ε χ coef ell z ᵥ*
      physicalMellinOuterModelInv a b d χ z
    dTube=d → 128 ≤ d*a → (∀ z∈K, 128 ≤ d*z.re) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    (∀ k : Fin 2, ContinuousOn (fun z => Htag z k) K) ∧
    ∀ k : Fin 2, EqOn (fun z => (H z).ofLp k) (fun z => Htag z k)
      (K ∩ {z | LensTransitionRange ρ Q.c₁ Q.C₁ ‖F tip z‖ ∧ actualStoppedTurnStrictAngularFace tip tag θ (F tip z)}) := by
  intro θ ε d H Htag hdEq hA hClear hInt
  constructor
  · intro k z hz
    have hEnds := And.intro HS.graph.left_end HS.graph.right_end
    have hRight (s : ℝ) (hs : s∈Ioo (-b) b) : a < χ s := (HS.graph.graph_value s hs).1
    have hCut : z∉curvedCut b χ := by
      intro he
      apply hKoff z hz
      rw [physicalMomentPoint_range_eq hEnds]
      exact Or.inl he
    have hc := actual_mellin_outer_lip_fixed_label_H_continuousAt (R:=R) hq coef τ hX ell tag
      hu hh hb hρ ha hb₂ hqdeg HS.graph.graph_cont hEnds hRight hCut (hKoff z hz)
      HT HS hdEq hA (hClear z hz) hInt
    exact ((continuous_apply k).continuousAt.comp hc).continuousWithinAt
  · intro k z hz
    obtain ⟨hDz,hYz,hCz⟩ := hKgeo z hz.1
    have hΘ : 0 ≤ θ (‖F tip z‖^2) := (actualStoppedTurnAngleAtSq_pos hz.2.1).le
    have hLab := actualStoppedTurnStrictAngularFace_label hΘ hz.2.2
    change (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell z).ofLp k = Htag z k
    rw [d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ coef ell hDz,
      d8ActualStoppedOuterLensLabel_endpoint E Q F ρ χ tip hOrder hYz hCz]
    change ((physicalMellinLensRow (endpointTwoLipAngularRegion tip θ (F tip z))
      q p a b u h R lam d ε χ coef ell z) ᵥ* physicalMellinOuterModelInv a b d χ z) k = Htag z k
    simpa only [hLab,Htag]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actualStoppedTurnStrictAngularFace_label
#print axioms Nuttall.DeficitI.actual_stopped_H_exterior_turn_strict_face_continuous_completion

#print axioms Nuttall.DeficitI.actualStoppedTurnAngleAtSq_pos
