import Nuttall.DeficitIActualStoppedOuterActiveLabelCutTube
import Nuttall.DeficitIMellinActualExteriorRow
import Nuttall.DeficitICauchyActualRawNoneExteriorTuple

namespace Nuttall.DeficitI
open Complex Set Filter Metric Bornology TruncatedDeformation CurvedRoot
open RightStripBoundary LowerEndpointGraph HomogeneousRow LensCommonCollar LensPhysicalOrientation PhysicalCutClearance SzegoLocalTubeBound OuterLog
open scoped Topology Matrix
noncomputable section

private theorem actual_cocompact_eventually_norm_ge (r : ℝ) :
    ∀ᶠ z : ℂ in cocompact ℂ, r ≤ ‖z‖ := by
  rw [← Metric.cobounded_eq_cocompact]
  refine (Metric.hasBasis_cobounded_compl_ball (0:ℂ)).eventually_iff.mpr
    ⟨max 1 r, trivial,?_⟩
  intro z hz
  rw [mem_compl_iff,mem_ball,dist_zero_right,not_lt] at hz
  exact (le_max_right _ _).trans hz

set_option maxHeartbeats 1500000 in
/-- The literal stopped selector is raw-none in *all* large complex
directions, including both upper/lower and both left/right sides of a
growing square. The active label confinement is on the actual cut. -/
theorem actual_stopped_H_eventually_raw_none_cocompact
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ δ Kmax M : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ)) :
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    (∀ y∈Icc yL yU, y∈Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell =ᶠ[cocompact ℂ]
      d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell none := by
  intro yL yU g hMid
  let Λ := max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m))
  let tag := d8ActualStoppedOuterLensLabel E Q ρ F χ
  have hAct := actual_stopped_outer_activeLabel_infDist_le E Q F F₁ F₂ Z₁ C hρ hSmall hAxis hMid
  have hKN : (curvedCut b χ).Nonempty :=
    ⟨(E true).chart.Z (-(0:ℂ)), hAxis true 0 ⟨le_rfl,
      (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le⟩⟩
  have hD (t : Bool) : ∀ᶠ z : ℂ in cocompact ℂ, (E t).ρ ≤ ‖z-(E t).chart.tip‖ := by
    filter_upwards [actual_cocompact_eventually_norm_ge ((E t).ρ+‖(E t).chart.tip‖)] with z hz
    have hv := norm_add_le (z-(E t).chart.tip) (E t).chart.tip
    rw [sub_add_cancel] at hv
    linarith only [hv,hz]
  filter_upwards [hD false,hD true,actual_cocompact_eventually_norm_ge (Kmax+Λ*ρ+1)]
    with z hz₀ hz₁ hzK
  have hDist : Λ*ρ+1 ≤ infDist z (curvedCut b χ) := by
    apply (Metric.le_infDist hKN).2
    intro k hk
    have hkB := (HT.cut_geometry.pointwise k hk).2.2
    have hv := norm_add_le (z-k) k
    rw [sub_add_cancel] at hv
    rw [dist_eq_norm]
    linarith only [hzK,hkB,hv]
  have ht : tag z=none := by
    by_contra hn
    have hl : infDist z (curvedCut b χ) ≤ Λ*ρ := hAct z hn
    linarith only [hl,hDist]
  have hOut (t : Bool) : (E t).ρ ≤ ‖z-(E t).chart.tip‖ := by
    cases t
    · exact hz₀
    · exact hz₁
  have H := d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ c ell hOut
  change tag z = none at ht
  change _ = d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell (tag z) z at H
  exact H.trans (congrArg (fun l => d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell l z) ht)

/-- Uniform far-field bound for the literal H, on the same actual
homogeneous row and its actual moments. No old-source point is used,
and the result is independent of the complex direction of escape. -/
theorem actual_stopped_H_decay_cocompact_of_D7
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hp : 0 < p) {a b u h R lam d ε ρ δ Kmax M Xr L η B G : ℝ}
    {χ : ℝ→ℝ} {U V W : Set ℂ} (c : Fin p→ℂ) (ell : ℂ)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (DP : PhaseData a b u h R lam ε) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (hFar : ∃ RF KF : ℝ, 0 < RF ∧ 0 ≤ KF ∧
      ∀ w : ℂ, RF≤‖w‖ → w∉range (physicalMomentPoint a b χ) →
        ‖physicalMellinY₂ q p a b d ε χ c w‖ ≤ KF/‖w‖^(p+1)) :
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    (∀ y∈Icc yL yU, y∈Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    ∃ K≥0, ∀ᶠ z : ℂ in cocompact ℂ, z∉range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(H z).ofLp j‖ ≤ K/‖z‖ := by
  intro yL yU g H hMid
  obtain ⟨K,hK,hDecay⟩ := actual_mellin_exteriorRow_decay_of_D7 (q:=q) hp DP hDegree HS c ell hFar
  have hNone := actual_stopped_H_eventually_raw_none_cocompact E Q F F₁ F₂ Z₁
    q p a b u h R lam d ε ρ δ Kmax M χ c ell C hρ hSmall hAxis HT hMid
  refine ⟨K,hK,?_⟩
  filter_upwards [hDecay,hNone] with z hz hN
  intro hOff j
  let row := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell none z
  have hN' : H z = row := hN
  rw [hN']
  have hPair := d8ActualMellinLipRawRow_none_coordinates_eq_exteriorRow q p a b u h R lam d ε χ c ell z
  change (row.ofLp 0,row.ofLp 1) = _ at hPair
  fin_cases j
  · change ‖row.ofLp 0‖ ≤ K/‖z‖
    have he : row.ofLp 0 = _ := congrArg Prod.fst hPair
    rw [he]
    exact (hz hOff).1
  · change ‖row.ofLp 1‖ ≤ K/‖z‖
    have he : row.ofLp 1 = _ := congrArg Prod.snd hPair
    rw [he]
    exact (hz hOff).2

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_eventually_raw_none_cocompact
#print axioms Nuttall.DeficitI.actual_stopped_H_decay_cocompact_of_D7
