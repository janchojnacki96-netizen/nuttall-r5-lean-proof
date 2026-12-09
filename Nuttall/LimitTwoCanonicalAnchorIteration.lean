import Nuttall.LimitTwoCanonicalAnchor
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Local endpoint germs for the actual canonical reduction. This
settles the integration constants at 0 at each finite reduction depth,
independently of the later comparison across positive theta knots. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped Topology

/-- One step of the canonical quotient/derivative reduction. -/
noncomputable def canonicalReduce (f : ℕ → ℝ → ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  deriv (fun v => f (j+1) v / f 0 v) u

private theorem canonical_quotient_germ {b j : ℕ} (f : ℕ → ℝ → ℝ)
    {g h : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg₀ : 0 < g 0)
    (hg_eq : f 0 =ᶠ[𝓝[>] (0:ℝ)] fun u => u^(b+0)*g u)
    (hh_eq : f (j+1) =ᶠ[𝓝[>] (0:ℝ)] fun u => u^(b+(j+1))*h u) :
    (fun u => f (j+1) u / f 0 u) =ᶠ[𝓝[>] (0:ℝ)]
      (fun u => u^(j+1)*(h u/g u)) := by
  have hn : ∀ᶠ u in 𝓝 (0:ℝ), g u ≠ 0 :=
    hg.continuousAt.tendsto.eventually ((eventually_gt_nhds hg₀).mono fun _ hx => hx.ne')
  have hg_ne := hn.filter_mono (nhdsWithin_le_nhds :
    𝓝[Set.Ioi (0:ℝ)] (0:ℝ) ≤ 𝓝 (0:ℝ))
  filter_upwards [hg_eq, hh_eq, hg_ne, self_mem_nhdsWithin] with u hug huh hune hu
  have hu' : 0 < u := hu
  rw [huh, hug, Nat.add_zero, pow_add]
  field_simp [hu'.ne', hune]
  <;> ring

/-- The order on the right of zero is preserved in the expected
triangular form: at level zero it is b+j, after dividing by the
leading column and differentiating the (j+1)-st column it is j.
The new analytic factor has strictly positive constant coefficient. -/
theorem canonicalReduce_anchor_germ {b : ℕ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ 0 < h 0 ∧
      f j =ᶠ[𝓝[>] (0:ℝ)] fun u => u^(b+j)*h u) :
    ∀ j, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ 0 < h 0 ∧
      canonicalReduce f j =ᶠ[𝓝[>] (0:ℝ)] fun u => u^j*h u := by
  intro j
  obtain ⟨g, hg, hg₀, hg_eq⟩ := hf 0
  obtain ⟨h, hh, hh₀, hh_eq⟩ := hf (j+1)
  let q := fun u => h u / g u
  have hq : AnalyticAt ℝ q 0 := hh.div hg hg₀.ne'
  have heq : (fun u => f (j+1) u / f 0 u) =ᶠ[𝓝[>] (0:ℝ)]
      (fun u => u^(j+1)*q u) := canonical_quotient_germ f hg hg₀ hg_eq hh_eq
  let r := fun u => ((j:ℝ)+1)*q u + u*deriv q u
  have hr : AnalyticAt ℝ r 0 := (analyticAt_const.mul hq).add (analyticAt_id.mul hq.deriv)
  have hr₀ : 0 < r 0 := by
    dsimp [r, q]
    rw [zero_mul, add_zero]
    exact mul_pos (by positivity) (div_pos hh₀ hg₀)
  refine ⟨r, hr, hr₀, ?_⟩
  have hder := heq.derivWithin
  have hqa := hq.eventually_analyticAt
  have hqa' := hqa.filter_mono (nhdsWithin_le_nhds :
    𝓝[Set.Ioi (0:ℝ)] (0:ℝ) ≤ 𝓝 (0:ℝ))
  filter_upwards [hder, hqa', self_mem_nhdsWithin] with u he hqu hu
  rw [derivWithin_of_isOpen isOpen_Ioi hu, derivWithin_of_isOpen isOpen_Ioi hu] at he
  rw [canonicalReduce, he]
  have hpow := (hasDerivAt_id u).pow (j+1)
  have hp := hpow.mul hqu.differentiableAt.hasDerivAt
  change HasDerivAt (fun v => v^(j+1)*q v) _ u at hp
  rw [hp.deriv]
  dsimp [r, id]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  ring

/-- A positive-index right-normalized column has zero anchor whenever
its original family has the triangular analytic germ. -/
theorem canonicalAnchor_zero_of_germ {b : ℕ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ 0 < h 0 ∧
      f j =ᶠ[𝓝[>] (0:ℝ)] fun u => u^(b+j)*h u) (j : ℕ) :
    Tendsto (fun u => f (j+1) u / f 0 u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨g, hg, hg₀, hg_eq⟩ := hf 0
  obtain ⟨h, hh, hh₀, hh_eq⟩ := hf (j+1)
  let q := fun u => h u / g u
  have hq : AnalyticAt ℝ q 0 := hh.div hg hg₀.ne'
  have hc : ContinuousAt (fun u : ℝ => u^(j+1)*q u) 0 :=
    (continuousAt_id.pow _).mul hq.continuousAt
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds :
    𝓝[Set.Ioi (0:ℝ)] (0:ℝ) ≤ 𝓝 (0:ℝ))
  have hz : ((0:ℝ)^(j+1))*q 0 = 0 := by simp
  rw [hz] at ht
  exact ht.congr' (canonical_quotient_germ f hg hg₀ hg_eq hh_eq).symm

/-- The actual full and single-mode canonical families have the
triangular analytic germs at every finite reduction depth. -/
theorem canonicalAnchor_actual_iterated_germs (b d : ℕ) :
    (∀ k, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ 0 < h 0 ∧
      (canonicalReduce^[d] (fun k => shiftedMoment (b+k))) k =ᶠ[𝓝[>] (0:ℝ)]
        fun u => u^((if d=0 then b else 0)+k)*h u) ∧
    (∀ k, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ 0 < h 0 ∧
      (canonicalReduce^[d] (fun k => tailMomentWeight (b+k))) k =ᶠ[𝓝[>] (0:ℝ)]
        fun u => u^((if d=0 then b else 0)+k)*h u) := by
  have hinit (k : ℕ) : ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ 0 < h 0 ∧
      (tailMomentWeight (b+k) =ᶠ[𝓝[>] (0:ℝ)] fun u => u^(b+k)*h u) ∧
      (shiftedMoment (b+k) =ᶠ[𝓝[>] (0:ℝ)] fun u => u^(b+k)*h u) := by
    let N := b+k
    let h := fun u : ℝ => ((N.factorial:ℝ))⁻¹*(1-u/((N+1:ℕ):ℝ))
    have hana : AnalyticAt ℝ h 0 := by
      unfold h
      fun_prop (discharger := positivity)
    have hpos : 0 < h 0 := by simp [h]; positivity
    have he (u : ℝ) : tailMomentWeight N u = u^N*h u := by
      unfold tailMomentWeight h
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      field_simp
      <;> ring
    refine ⟨h, hana, hpos, Eventually.of_forall he, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1/3 by norm_num)).filter_mono
        (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0:ℝ)] (0:ℝ) ≤ 𝓝 (0:ℝ))] with u hu hu'
    have hupos : 0 < u := hu
    exact (shiftedMoment_eq_tailMomentWeight_on_small_interval _ hupos hu'.le).trans (he u)
  have H (f : ℕ → ℝ → ℝ)
      (hf : ∀ k, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ 0 < h 0 ∧
        f k =ᶠ[𝓝[>] (0:ℝ)] fun u => u^(b+k)*h u) :
      ∀ d k, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ 0 < h 0 ∧
        (canonicalReduce^[d] f) k =ᶠ[𝓝[>] (0:ℝ)] (fun u => u^((if d=0 then b else 0)+k)*h u) := by
    intro d
    induction d with
    | zero => simpa using hf
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      simpa using canonicalReduce_anchor_germ _ ih
  constructor
  · apply H _ _ d
    intro k
    obtain ⟨h, ha, hp, _, hf⟩ := hinit k
    exact ⟨h, ha, hp, hf⟩
  · apply H _ _ d
    intro k
    obtain ⟨h, ha, hp, hf, _⟩ := hinit k
    exact ⟨h, ha, hp, hf⟩

/-- All positive-index quotients of the actual families vanish at
the anchor, independently of the depth of the normalized family. -/
theorem canonicalAnchor_actual_iterated_zero (b d j : ℕ) :
    Tendsto (fun u => (canonicalReduce^[d] (fun k => shiftedMoment (b+k))) (j+1) u /
        (canonicalReduce^[d] (fun k => shiftedMoment (b+k))) 0 u) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun u => (canonicalReduce^[d] (fun k => tailMomentWeight (b+k))) (j+1) u /
        (canonicalReduce^[d] (fun k => tailMomentWeight (b+k))) 0 u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨hf, hg⟩ := canonicalAnchor_actual_iterated_germs b d
  exact ⟨canonicalAnchor_zero_of_germ _ hf _, canonicalAnchor_zero_of_germ _ hg _⟩

/-- A normalized positive-index column agrees with an analytic germ
whose value at zero is exactly zero. -/
theorem canonicalQuotient_analytic_anchor {b : ℕ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ 0 < h 0 ∧
      f j =ᶠ[𝓝[>] (0:ℝ)] fun u => u^(b+j)*h u) (j : ℕ) :
    ∃ Q : ℝ → ℝ, AnalyticAt ℝ Q 0 ∧ Q 0 = 0 ∧
      (fun u => f (j+1) u / f 0 u) =ᶠ[𝓝[>] (0:ℝ)] Q := by
  obtain ⟨g, hg, hg₀, hg_eq⟩ := hf 0
  obtain ⟨h, hh, _, hh_eq⟩ := hf (j+1)
  let Q := fun u => u^(j+1)*(h u/g u)
  have hQ : AnalyticAt ℝ Q 0 := (analyticAt_id.pow _).mul (hh.div hg hg₀.ne')
  exact ⟨Q, hQ, by simp [Q], canonical_quotient_germ f hg hg₀ hg_eq hh_eq⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.canonicalReduce_anchor_germ
#print axioms Nuttall.LimitTwo.canonicalAnchor_actual_iterated_zero

#print axioms Nuttall.LimitTwo.canonicalAnchor_actual_iterated_germs
#print axioms Nuttall.LimitTwo.canonicalQuotient_analytic_anchor
