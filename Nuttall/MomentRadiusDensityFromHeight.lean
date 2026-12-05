import Nuttall.MomentRadiusDensity

namespace Nuttall

open Filter Set
open scoped Topology

/-- An enumeration with finite height sections escapes every bounded
radius cutoff, even without any quantitative zero-counting estimate. -/
theorem tendsto_radius_atTop_of_finite_height (R γ : ℕ → ℝ)
    (hgeom : ∀ i, γ i ≤ R i) (H : ℝ → Finset ℕ)
    (hH : ∀ v i, i ∈ H v ↔ γ i ≤ v) : Tendsto R atTop atTop := by
  apply tendsto_atTop.2
  intro v
  filter_upwards [eventually_ge_atTop ((H v).sup id + 1)] with K hK
  by_contra! h
  have hk : K∈H v := (hH v K).mpr ((hgeom K).trans h.le)
  have Hsup : K ≤ (H v).sup id := Finset.le_sup (f:=id) hk
  omega

/-- At the radius of index K, all earlier indices are below the same
height cutoff. Conversely every simple line zero of strictly lower
height is among those indices. At most one simple line zero is tied
at the cutoff, even if the radius group contains other zeros. -/
theorem radius_prefix_height_comparison
    (R γ : ℕ → ℝ) (hR : Monotone R) (hgeom : ∀ i, γ i ≤ R i)
    (simple : ℕ → Prop) [DecidablePred simple]
    (hline : ∀ i, simple i → R i=γ i)
    (hinj : Set.InjOn γ {i | simple i})
    (H : ℝ → Finset ℕ) (hH : ∀ v i, i ∈ H v ↔ γ i ≤ v) (K : ℕ) :
    K ≤ (H (R K)).card ∧
      ((H (R K)).filter simple).card ≤ ((Finset.range K).filter simple).card+1 := by
  constructor
  · have hh : Finset.range K ⊆ H (R K) := by
      intro i hi
      have hi' : i ≤ K := (Finset.mem_range.mp hi).le
      exact (hH _ _).mpr ((hgeom i).trans (hR hi'))
    simpa only [Finset.card_range] using Finset.card_le_card hh
  · let A := (H (R K)).filter simple
    let B := (Finset.range K).filter simple
    have hc : (A \ B).card ≤ 1 := by
      rw [Finset.card_le_one]
      have hEq (i : ℕ) (hi : i∈A \ B) : simple i ∧ γ i=R K := by
        have hA := (Finset.mem_sdiff.mp hi).1
        obtain ⟨hHeight,hSimple⟩ := Finset.mem_filter.mp hA
        have hnot := (Finset.mem_sdiff.mp hi).2
        have hiK : K ≤ i := by
          apply Nat.le_of_not_gt
          intro h
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,hSimple⟩)
        have hineq : R K ≤ γ i := (hR hiK).trans_eq (hline i hSimple)
        exact ⟨hSimple,le_antisymm ((hH _ _).mp hHeight) hineq⟩
      intro i hi j hj
      obtain ⟨hi',hie⟩ := hEq i hi
      obtain ⟨hj',hje⟩ := hEq j hj
      exact hinj hi' hj' (hie.trans hje.symm)
    have Hc := Finset.card_union_le A B
    have Hs := Finset.card_sdiff_add_card A B
    have Hab : A.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_left
    change A.card ≤ B.card+1
    omega

/-- A height-order lower proportion of simple critical-line zeros
transfers to a lower density of strict adjacent gaps in radius order.
The proof handles tied radii with at most one lost simple zero and
then one final incomplete radius group; it needs no asymptotic
equality of the height and radius counts. -/
theorem radius_gap_proportion_of_height
    (R γ : ℕ → ℝ) (hR : Monotone R) (hRunbounded : Tendsto R atTop atTop)
    (hgeom : ∀ i, γ i ≤ R i) (simple : ℕ → Prop) [DecidablePred simple]
    (hline : ∀ i, simple i → R i=γ i)
    (hinj : Set.InjOn γ {i | simple i})
    (H : ℝ → Finset ℕ) (hH : ∀ v i, i ∈ H v ↔ γ i ≤ v) (c : ℝ)
    (hheight : ∀ ε : ℝ, 0<ε → ∀ᶠ v : ℝ in atTop,
      (c-ε)*((H v).card:ℝ) ≤ (((H v).filter simple).card:ℝ))
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ K : ℕ in atTop, c-ε ≤ (((Finset.range K).filter fun n => R n<R (n+1)).card:ℝ)/(K:ℝ) := by
  let S (K : ℕ) := (Finset.range K).filter simple
  apply radius_gap_eventually_proportion R γ hR S
    (fun K => (Finset.filter_subset _ _).trans (Finset.range_mono (Nat.le_succ K)))
    (fun K i hi => hline i (Finset.mem_filter.mp hi).2)
    (fun K i hi j hj h => hinj (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 h)
    c _ ε hε
  intro η hη
  by_cases hc : c ≤ η
  · exact Eventually.of_forall fun K => (sub_nonpos.mpr hc).trans (by positivity)
  have hc' : 0 ≤ c-η/2 := by linarith only [le_of_not_ge hc,hη]
  have hInv : Tendsto (fun K : ℕ => 1/(K:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsmall : ∀ᶠ K : ℕ in atTop, 1/(K:ℝ)<η/2 :=
    hInv.eventually (gt_mem_nhds (by positivity : 0<η/2))
  filter_upwards [hRunbounded.eventually (hheight (η/2) (by positivity)),hsmall,
    eventually_ge_atTop (1:ℕ)] with K hp hs hK
  obtain ⟨hN,hS⟩ := radius_prefix_height_comparison R γ hR hgeom simple hline hinj H hH K
  have hN' : (K:ℝ) ≤ ((H (R K)).card:ℝ) := by exact_mod_cast hN
  have hS' : (((H (R K)).filter simple).card:ℝ) ≤ ((S K).card:ℝ)+1 := by
    exact_mod_cast hS
  have hK' : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hb : (c-η/2)*(K:ℝ) ≤ ((S K).card:ℝ)+1 :=
    ((mul_le_mul_of_nonneg_left hN' hc').trans hp).trans hS'
  have hdiv := (le_div_iff₀ hK').2 hb
  rw [add_div] at hdiv
  linarith only [hdiv,hs]

#print axioms radius_prefix_height_comparison
#print axioms radius_gap_proportion_of_height

end Nuttall
