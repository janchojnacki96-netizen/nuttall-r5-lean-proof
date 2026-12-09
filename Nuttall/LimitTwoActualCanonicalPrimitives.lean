import Nuttall.LimitTwoCanonicalPrimitive
import Nuttall.LimitTwoActualCanonicalWeights

/-! Regularity need only hold through the last continuous derivative.
The top derivative may jump at a positive theta knot, but appears
under the integral as the derivative of an absolutely continuous
quotient. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped ContDiff Topology

/-- At each step local Lipschitz regularity of all surviving jets is
inherited from the previous smaller-index jets by division and
differentiation, as long as the proper leading columns are positive. -/
theorem canonicalReduce_iterated_jets {p : ℕ} {a B : ℝ} (f : ℕ → ℝ → ℝ)
    (hC : ∀ j < p, ContDiffOn ℝ ((p-2:ℕ):ℕ∞ω) (f j) (Ioo a B))
    (hJ : ∀ j < p, ∀ k ≤ p-2, LocallyLipschitzOn (Ioo a B) (iteratedDeriv k (f j)))
    (h0 : ∀ d, d+1 < p → ∀ x ∈ Ioo a B, 0 < canonicalWeight f d x) :
    ∀ d, d+1 < p → ∀ j < p-d,
      ContDiffOn ℝ ((p-d-2:ℕ):ℕ∞ω) ((canonicalReduce^[d] f) j) (Ioo a B) ∧
        ∀ k ≤ p-d-2, LocallyLipschitzOn (Ioo a B) (iteratedDeriv k ((canonicalReduce^[d] f) j)) := by
  intro d
  induction d with
  | zero =>
    intro hd j hj
    simpa using And.intro (hC j (by omega)) (hJ j (by omega))
  | succ d ih =>
    intro hd j hj
    let g := canonicalReduce^[d] f
    let q := fun x => g (j+1) x/g 0 x
    have hg₀ := ih (by omega) 0 (by omega)
    have hgj := ih (by omega) (j+1) (by omega)
    have hd₀ (x : ℝ) (hx : x ∈ Ioo a B) : g 0 x ≠ 0 := (h0 d (by omega) x hx).ne'
    have hqC : ContDiffOn ℝ ((p-d-2:ℕ):ℕ∞ω) q (Ioo a B) :=
      hgj.1.div hg₀.1 hd₀
    have hqL (k : ℕ) (hk : k ≤ p-d-2) :
        LocallyLipschitzOn (Ioo a B) (iteratedDeriv k q) :=
      locallyLipschitzOn_iteratedDeriv_div isOpen_Ioo hgj.1 hg₀.1 hd₀ hgj.2 hg₀.2 k hk
    rw [Function.iterate_succ_apply']
    change ContDiffOn ℝ ((p-(d+1)-2:ℕ):ℕ∞ω) (deriv q) (Ioo a B) ∧ _
    constructor
    · apply isOpen_Ioo.contDiffOn_iff.mpr
      intro x hx
      exact ((isOpen_Ioo.contDiffOn_iff.mp hqC) hx).derivWithin (by
        exact_mod_cast (show (p-(d+1)-2)+1 ≤ p-d-2 by omega))
    · intro k hk
      change LocallyLipschitzOn (Ioo a B) (iteratedDeriv k (deriv q))
      rw [← iteratedDeriv_succ']
      exact hqL (k+1) (by omega)

/-- Proper leading weights of both actual canonical families stay
strictly positive across the positive knots. Only proper weights
are used as denominators in the primitive identity. -/
theorem eventually_actualCanonical_proper_weight_pos :
    ∀ᶠ r : ℕ in atTop, ∀ p L : ℕ, p ≤ r → r ≤ L → ∀ d, d+1 < p →
      ∀ u : ℝ, 0 < u → u ≤ shiftCriticalCutoff r →
        0 < canonicalWeight (fun j => shiftedMoment (L-1+j)) d u ∧
        0 < canonicalWeight (fun j => tailMomentWeight (L-1+j)) d u := by
  filter_upwards [eventually_fullModel_prefix_pos, eventually_ge_atTop (2:ℕ)] with
    r hP hr p L hp hL d hd u hu huB
  have hL₁ : 1 ≤ L := by omega
  have hF (k : ℕ) (hk : k ≤ d+1) : 0 < canonicalPrefix (fun j => shiftedMoment (L-1+j)) k u := by
    by_cases h : k = 0
    · simp [h]
    · rw [full_prefix_shiftedMoment hL₁]
      exact (hP L k hL (by omega) (by omega) u hu huB).2 (Or.inl (by omega))
  have hG (k : ℕ) (hk : k ≤ d+1) : 0 < canonicalPrefix (fun j => tailMomentWeight (L-1+j)) k u := by
    by_cases h : k = 0
    · simp [h]
    · rw [model_prefix_tailMomentWeight hL₁]
      exact (hP L k hL (by omega) (by omega) u hu huB).1
  constructor
  · apply canonicalWeight_pos_of_finitePrefix (n := d+1) _ u (by omega) _ hF
    intro j hj
    simpa only [Nat.add_sub_cancel] using
      (contDiff_shiftedMoment_of_lt (j := L-1+j) (k := d) (by omega)).contDiffAt (x := u)
  · apply canonicalWeight_pos_of_finitePrefix (n := d+1) _ u (by omega) _ hG
    intro j hj
    unfold tailMomentWeight
    fun_prop

/-- Abstract assembly of actual primitive identities from the verified
proper weights, local jets and analytic anchoring at zero. -/
theorem canonicalPrimitiveData_of_actualJets {p : ℕ} {B b : ℝ} (f : ℕ → ℝ → ℝ)
    (hb : 0 < b) (hbB : b < B)
    (hC : ∀ j < p, ContDiffOn ℝ ((p-2:ℕ):ℕ∞ω) (f j) (Ioo 0 B))
    (hJ : ∀ j < p, ∀ k ≤ p-2, LocallyLipschitzOn (Ioo 0 B) (iteratedDeriv k (f j)))
    (h0 : ∀ d, d+1 < p → ∀ x ∈ Ioo 0 B, 0 < canonicalWeight f d x)
    (hG : ∀ d, ∃ c : ℕ, ∀ j, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ 0 < h 0 ∧
      (canonicalReduce^[d] f) j =ᶠ[𝓝[>] (0:ℝ)] fun u => u^(c+j)*h u) :
    CanonicalPrimitiveData (fun d => canonicalReduce^[d] f) p 0 b := by
  intro d j hdj
  let g := canonicalReduce^[d] f
  have hd : d+1 < p := by omega
  have hdj' : j+1 < p-d := by omega
  have hJets := canonicalReduce_iterated_jets f hC hJ h0 d hd
  have hden (x : ℝ) (hx : x ∈ Ioo 0 B) : g 0 x ≠ 0 := (h0 d hd x hx).ne'
  have hgL : LocallyLipschitzOn (Ioo 0 B) (fun u => g (j+1) u/g 0 u) := by
    simpa only [iteratedDeriv_zero] using
      (locallyLipschitzOn_iteratedDeriv_div isOpen_Ioo
        (hJets _ hdj').1 (hJets 0 (by omega)).1 hden
        (hJets _ hdj').2 (hJets 0 (by omega)).2 0 (Nat.zero_le _))
  obtain ⟨c, hc⟩ := hG d
  have H (x : ℝ) (hx : 0 < x) (hxB : x < B) :=
    canonicalReduce_primitive_of_localLipschitz g hx hxB hgL hc (hden x ⟨hx,hxB⟩)
  change IntervalIntegrable ((canonicalReduce^[d+1] f) j) MeasureTheory.volume 0 b ∧
    ∀ x ∈ Ioc 0 b, g (j+1) x = g 0 x * ∫ t in 0..x, (canonicalReduce^[d+1] f) j t
  rw [Function.iterate_succ_apply']
  exact ⟨(H b hb hbB).1, fun x hx => (H x hx.1 (hx.2.trans_lt hbB)).2⟩

/-- Both genuine families have the required anchored primitive identities
all the way through the last possibly discontinuous derivative. The
auxiliary endpoint b can be any interior upper bound on the evaluation
nodes in the original spatial cube. -/
theorem eventually_actualCanonicalPrimitiveData :
    ∀ᶠ r : ℕ in atTop, ∀ p L : ℕ, p ≤ r → r ≤ L → ∀ b : ℝ, 0 < b → b < shiftCriticalCutoff r →
      CanonicalPrimitiveData
        (fun d => canonicalReduce^[d] (fun j => shiftedMoment (L-1+j))) p 0 b ∧
      CanonicalPrimitiveData
        (fun d => canonicalReduce^[d] (fun j => tailMomentWeight (L-1+j))) p 0 b := by
  filter_upwards [eventually_actualCanonical_proper_weight_pos, eventually_ge_atTop (2:ℕ)]
    with r h0 hr p L hp hL b hb hbB
  let B := shiftCriticalCutoff r
  let f := fun j => shiftedMoment (L-1+j)
  let g := fun j => tailMomentWeight (L-1+j)
  have he (j : ℕ) : p-2 < L-1+j := by omega
  have hFC (j : ℕ) (_ : j < p) : ContDiffOn ℝ ((p-2:ℕ):ℕ∞ω) (f j) (Ioo 0 B) :=
    (contDiff_shiftedMoment_of_lt (he j)).contDiffOn
  have hFJ (j : ℕ) (_ : j < p) (k : ℕ) (hk : k ≤ p-2) :
      LocallyLipschitzOn (Ioo 0 B) (iteratedDeriv k (f j)) := by
    have H := funext (iteratedDeriv_shiftedMoment_of_lt (hk.trans_lt (he j)))
    unfold f
    rw [H, show L-1+j-k = (L-1+j-k-1)+1 by omega]
    exact (locallyLipschitz_shiftedMoment_succ _).locallyLipschitzOn
  have hGC (j : ℕ) (_ : j < p) : ContDiffOn ℝ ((p-2:ℕ):ℕ∞ω) (g j) (Ioo 0 B) := by
    unfold g tailMomentWeight
    fun_prop
  have hGJ (j : ℕ) (_ : j < p) (k : ℕ) (hk : k ≤ p-2) :
      LocallyLipschitzOn (Ioo 0 B) (iteratedDeriv k (g j)) := by
    have H := funext (iteratedDeriv_tailMomentWeight (hk.trans (he j).le))
    unfold g
    rw [H]
    have h : ContDiff ℝ 1 (tailMomentWeight (L-1+j-k)) := by
      unfold tailMomentWeight
      fun_prop
    exact h.locallyLipschitz.locallyLipschitzOn
  constructor
  · apply canonicalPrimitiveData_of_actualJets f hb hbB hFC hFJ
    · exact fun d hd u hu => (h0 p L hp hL d hd u hu.1 hu.2.le).1
    · exact fun d => ⟨(if d=0 then L-1 else 0), (canonicalAnchor_actual_iterated_germs (L-1) d).1⟩
  · apply canonicalPrimitiveData_of_actualJets g hb hbB hGC hGJ
    · exact fun d hd u hu => (h0 p L hp hL d hd u hu.1 hu.2.le).2
    · exact fun d => ⟨(if d=0 then L-1 else 0), (canonicalAnchor_actual_iterated_germs (L-1) d).2⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.canonicalReduce_iterated_jets
#print axioms Nuttall.LimitTwo.eventually_actualCanonical_proper_weight_pos

#print axioms Nuttall.LimitTwo.eventually_actualCanonicalPrimitiveData
