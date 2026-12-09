import Nuttall.LimitTwoCanonicalAnchorIteration
import Nuttall.LimitTwoCanonicalOneOmission
import Nuttall.LocalJetRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Anchoring the genuine derivative integral requires more than the
limit at 0. Here we join a genuine analytic germ at 0 to the local
Lipschitz quotient on the positive interval. -/

namespace Nuttall.LimitTwo

open Filter Set MeasureTheory
open scoped Topology ContDiff

/-- A locally Lipschitz quotient with a zero analytic extension at the
anchor is the integral of its actual derivative from that anchor.
This lemma does not postulate differentiability at the positive knots. -/
theorem integral_deriv_from_analytic_anchor {q Q : ℝ → ℝ} {x B : ℝ}
    (hx : 0 < x) (hxB : x < B) (hLoc : LocallyLipschitzOn (Ioo 0 B) q)
    (hQ : AnalyticAt ℝ Q 0) (hQ₀ : Q 0 = 0)
    (hEq : q =ᶠ[𝓝[>] (0:ℝ)] Q) :
    IntervalIntegrable (deriv q) volume 0 x ∧ (∫ t in 0..x, deriv q t) = q x := by
  let ext (t : ℝ) := if t=0 then (0:ℝ) else q t
  have hExtEq : ext =ᶠ[𝓝[≥] (0:ℝ)] Q := by
    change {t | ext t = Q t} ∈ 𝓝[Ici (0:ℝ)] (0:ℝ)
    rw [← Ioi_insert, mem_nhdsWithin_insert]
    refine ⟨by simp [ext, hQ₀], ?_⟩
    filter_upwards [hEq, self_mem_nhdsWithin] with t ht hpos
    have hpos' : 0 < t := hpos
    simpa [ext, hpos'.ne'] using ht
  have hExtend : LocallyLipschitzOn (Icc 0 x) ext := by
    intro t ht
    by_cases h0 : t = 0
    · subst t
      have hHelp : ContDiffAt ℝ 1 Q 0 := hQ.contDiffAt
      obtain ⟨K, V, hV, hKV⟩ := hHelp.exists_lipschitzOnWith
      have hE := hExtEq.filter_mono
        (nhdsWithin_mono (0:ℝ) (show Icc 0 x ⊆ Ici 0 from fun _ z => z.1))
      have hV' : V ∈ 𝓝[Icc 0 x] (0:ℝ) := mem_nhdsWithin_of_mem_nhds hV
      refine ⟨K, V ∩ {y | ext y = Q y}, inter_mem hV' hE, ?_⟩
      intro y hy z hz
      rw [hy.2, hz.2]
      exact hKV hy.1 hz.1
    · have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
      have htB : t < B := ht.2.trans_lt hxB
      obtain ⟨K, V, hV, hKV⟩ := hLoc (show t ∈ Ioo 0 B from ⟨hp,htB⟩)
      have hV₀ : V ∈ 𝓝 t := by
        rwa [IsOpen.nhdsWithin_eq isOpen_Ioo (show t ∈ Ioo 0 B from ⟨hp,htB⟩)] at hV
      have hV' : V ∈ 𝓝[Icc 0 x] t := mem_nhdsWithin_of_mem_nhds hV₀
      have hP' : Ioi (0:ℝ) ∈ 𝓝[Icc 0 x] t :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)
      refine ⟨K, V ∩ Ioi 0, inter_mem hV' hP', ?_⟩
      intro y hy z hz
      have hy' : 0 < y := hy.2
      have hz' : 0 < z := hz.2
      simpa only [ext, if_neg hy'.ne', if_neg hz'.ne'] using hKV hy.1 hz.1
  obtain ⟨K, hK⟩ := hExtend.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hAC : AbsolutelyContinuousOnInterval ext 0 x := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    rwa [uIcc_of_le hx.le]
  have hder : EqOn (deriv ext) (deriv q) (uIoc 0 x) := by
    rw [uIoc_of_le hx.le]
    intro t ht
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht.1] with y hy
    exact if_neg (mem_Ioi.mp hy).ne'
  refine ⟨hAC.intervalIntegrable_deriv.congr hder, ?_⟩
  have htr : (∫ t in 0..x, deriv ext t) = ∫ t in 0..x, deriv q t :=
    intervalIntegral.integral_congr_ae_restrict ((ae_restrict_mem measurableSet_uIoc).mono hder)
  rw [← htr, hAC.integral_deriv_eq_sub]
  simp [ext, hx.ne']

/-- The anchor and local regularity together are exactly the primitive
condition for one genuine canonical quotient. -/
theorem canonicalReduce_primitive_of_localLipschitz {b j : ℕ} (f : ℕ → ℝ → ℝ) {x B : ℝ}
    (hx : 0 < x) (hxB : x < B)
    (hLoc : LocallyLipschitzOn (Ioo 0 B) (fun u => f (j+1) u/f 0 u))
    (hf : ∀ k, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ 0 < h 0 ∧
      f k =ᶠ[𝓝[>] (0:ℝ)] fun u => u^(b+k)*h u)
    (hf₀ : f 0 x ≠ 0) :
    IntervalIntegrable (canonicalReduce f j) volume 0 x ∧
      f (j+1) x = f 0 x * ∫ t in 0..x, canonicalReduce f j t := by
  obtain ⟨Q, hQ, hQ₀, hEq⟩ := canonicalQuotient_analytic_anchor f hf j
  have H := integral_deriv_from_analytic_anchor hx hxB hLoc hQ hQ₀ hEq
  change IntervalIntegrable (canonicalReduce f j) volume 0 x ∧
    (∫ t in 0..x, canonicalReduce f j t) = f (j+1) x/f 0 x at H
  refine ⟨H.1, ?_⟩
  rw [H.2]
  field_simp [hf₀]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.integral_deriv_from_analytic_anchor
#print axioms Nuttall.LimitTwo.canonicalReduce_primitive_of_localLipschitz
