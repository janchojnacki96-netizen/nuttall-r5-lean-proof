import Nuttall.DeficitIDeformationLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Nuttall.DeficitI.DeformationDensity

open Complex Set MeasureTheory
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.DeformationLimit
open scoped Interval

noncomputable section

set_option maxHeartbeats 800000

def graphDensity (a b : ℝ) (w : ℂ)
    (χ χ' : ℝ → ℝ) (y : ℝ) : ℂ :=
  deformationKernel a b w
    (cartPoint (χ y) y) *
      ((χ' y : ℂ) + Complex.I)

def verticalDensity (a b : ℝ) (w : ℂ)
    (y : ℝ) : ℂ :=
  deformationKernel a b w
    (cartPoint a y) * Complex.I

/-- Nonvanishing of the actual denominator,
including the pole factor. -/
theorem graph_denominator_ne_zero
    {a b M σ x y : ℝ} {w : ℂ}
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hx : x ≤ M)
    (hy : y ∈ Ioo (-b) b) :
    stripRoot a b (cartPoint x y) *
      (cartPoint x y-w) ≠ 0 := by
  have hg :=
    (cutPoint_domain_gap hσ hM hx hy).2

  have hw : cartPoint x y-w ≠ 0 := by
    intro H
    rw [H, norm_zero] at hg
    linarith

  exact mul_ne_zero
    (Complex.exp_ne_zero _) hw

/-- Integrability of the graph density is
derived from the existing endpoint majorant. -/
theorem graphDensity_integrable
    {a b M σ L : ℝ} {w : ℂ}
    {χ χ' : ℝ → ℝ}
    (hb : 0 < b)
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hχ : ∀ y ∈ Ioo (-b) b, χ y ≤ M)
    (hd : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L) :
    IntervalIntegrable
      (graphDensity a b w χ χ')
      volume (-b) b := by

  have hcomp : ContinuousOn
      (fun y => deformationKernel a b w
        (cartPoint (χ y) y))
      (Ioo (-b) b) := by
    intro y hy
    have hz :=
      (cutPoint_domain_gap
        hσ hM (hχ y hy) hy).1
    have hg : ContinuousAt (fun t => cartPoint (χ t) t) y :=
      (graph_hasDerivAt (hd y hy)).continuousAt
    exact ((deformationKernel_diff hz).continuousAt.comp (f := fun t => cartPoint (χ t) t) hg).continuousWithinAt

  have hJc : ContinuousOn
      (fun y => (χ' y : ℂ)+Complex.I)
      (Ioo (-b) b) :=
    (Complex.continuous_ofReal.comp_continuousOn' hc).add
      continuousOn_const

  apply integrable_of_edge_bound hb
    (C := (L+1)/(σ*Real.sqrt b))

  · exact hcomp.mul hJc

  · intro y hy
    have hG := kernel_edge_bound
      (a := a) hb hσ hM (hχ y hy) hy

    have hJ :
        ‖(χ' y : ℂ)+Complex.I‖ ≤ L+1 := by
      calc
        _ ≤ ‖(χ' y : ℂ)‖+‖Complex.I‖ :=
          norm_add_le _ _
        _ = |χ' y|+1 := by
          rw [Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I]
        _ ≤ _ := by linarith [hL y hy]

    have hEn : 0 ≤ edgeEnvelope b y := by
      unfold edgeEnvelope
      exact add_nonneg
        (Real.rpow_nonneg
          (by linarith [hy.1]) _)
        (Real.rpow_nonneg
          (by linarith [hy.2]) _)

    unfold graphDensity
    rw [norm_mul]

    calc
      _ ≤ ((1/(σ*Real.sqrt b)) *
          edgeEnvelope b y)*(L+1) :=
        mul_le_mul hG hJ
          (norm_nonneg _)
          (mul_nonneg (by positivity) hEn)
      _ = _ := by ring

/-- The vertical density is the constant-graph
specialization, not a new convergence proof. -/
theorem verticalDensity_integrable
    {a b M σ : ℝ} {w : ℂ}
    (hb : 0 < b)
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (haM : a ≤ M) :
    IntervalIntegrable
      (verticalDensity a b w)
      volume (-b) b := by
  have H := graphDensity_integrable
    (a := a) (L := 0)
    (χ := fun _ => a)
    (χ' := fun _ => 0)
    hb hσ hM
    (fun _ _ => haM)
    (fun y _ => hasDerivAt_const y a)
    continuousOn_const
    (fun _ _ => by norm_num)

  change IntervalIntegrable (fun y => deformationKernel a b w (cartPoint a y) * Complex.I) volume (-b) b
  have heq : graphDensity a b w (fun _ => a) (fun _ => 0) =
      fun y => deformationKernel a b w (cartPoint a y) * Complex.I := by
    funext y
    unfold graphDensity
    simp
  rwa [heq] at H

/-- Interior derivative control and endpoint
continuity imply the closed-interval bound. -/
theorem graph_increment_bound
    {b L x y : ℝ} {χ χ' : ℝ → ℝ}
    (hc : ContinuousOn χ (Icc (-b) b))
    (hd : ∀ t ∈ Ioo (-b) b,
      HasDerivAt χ (χ' t) t)
    (hL : ∀ t ∈ Ioo (-b) b, |χ' t| ≤ L)
    (hx : x ∈ Icc (-b) b)
    (hy : y ∈ Icc (-b) b)
    (hxy : x ≤ y) :
    |χ y-χ x| ≤ L*(y-x) := by

  rcases eq_or_lt_of_le hxy with H | H

  · subst y
    simp

  · have hs : Icc x y ⊆ Icc (-b) b := by
      intro t ht
      exact ⟨hx.1.trans ht.1,
        ht.2.trans hy.2⟩

    have hsi : Ioo x y ⊆ Ioo (-b) b := by
      intro t ht
      exact ⟨hx.1.trans_lt ht.1,
        ht.2.trans_le hy.2⟩

    obtain ⟨t, ht, he⟩ :=
      exists_hasDerivAt_eq_slope
        χ χ' H (hc.mono hs)
        (fun t ht => hd t (hsi ht))

    have H' := hL t (hsi ht)

    rw [he, abs_div,
      abs_of_pos (sub_pos.mpr H)] at H'

    exact (div_le_iff₀
      (sub_pos.mpr H)).mp H'

/-- Endpoint connector lengths are consequences
of the same slope bound used for integrability. -/
theorem graph_endpoint_width
    {a b L δ : ℝ} {χ χ' : ℝ → ℝ}
    (hδ : δ ∈ Ioo 0 b)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hd : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (χ' y) y)
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hleft : χ (-b) = a)
    (hright : χ b = a) :
    χ (-b+δ)-a ≤ L*δ ∧
      χ (b-δ)-a ≤ L*δ := by

  have hb : 0 < b := hδ.1.trans hδ.2

  have hlo : -b+δ ∈ Icc (-b) b :=
    ⟨by linarith [hδ.1],
      by linarith [hδ.2]⟩

  have hhi : b-δ ∈ Icc (-b) b :=
    ⟨by linarith [hδ.2],
      by linarith [hδ.1]⟩

  have HL := graph_increment_bound
    hc hd hL
    (x := -b) (y := -b+δ)
    ⟨le_rfl, by linarith⟩ hlo
    (by linarith [hδ.1])

  have HR := graph_increment_bound
    hc hd hL
    (x := b-δ) (y := b)
    hhi ⟨by linarith, le_rfl⟩
    (by linarith [hδ.1])

  rw [hleft] at HL
  rw [hright, abs_sub_comm] at HR

  constructor
  · calc
      _ ≤ |χ (-b+δ)-a| := le_abs_self _
      _ ≤ _ := HL
      _ = L*δ := by ring
  · calc
      _ ≤ |χ (b-δ)-a| := le_abs_self _
      _ ≤ _ := HR
      _ = L*δ := by ring

/-- All integrability and connector hypotheses
of deformation_limit are discharged. -/
theorem deformation_limit_of_graph_bounds
    {a b M σ L : ℝ} {w : ℂ}
    {χ χ' : ℝ → ℝ}
    (hb : 0 < b)
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hχ : ∀ y ∈ Ioo (-b) b,
      a ≤ χ y ∧ χ y ≤ M)
    (hd : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hcont : ContinuousOn χ (Icc (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hleft : χ (-b) = a)
    (hright : χ b = a) :
    (∫ y in (-b)..b,
      graphDensity a b w χ χ' y) =
    ∫ y in (-b)..b,
      verticalDensity a b w y := by

  have hzero : (0 : ℝ) ∈ Ioo (-b) b :=
    ⟨by linarith, hb⟩

  have haM : a ≤ M :=
    (hχ 0 hzero).1.trans (hχ 0 hzero).2

  have hK := graphDensity_integrable
    (a := a) hb hσ hM
    (fun y hy => (hχ y hy).2)
    hd hc hL

  have hV := verticalDensity_integrable
    (a := a) hb hσ hM haM

  have hends : ∀ δ ∈ Ioo 0 b,
      χ (-b+δ)-a ≤ L*δ ∧
        χ (b-δ)-a ≤ L*δ :=
    fun δ hδ => graph_endpoint_width
      hδ hcont hd hL hleft hright

  exact deformation_limit
    hb hσ hM hχ hd hc hK hV hends

/-- Local algebraic adapter for the missing D5
phase-graph slope estimate. -/
theorem phase_graph_slope_bound
    {A : ℂ} {d L : ℝ}
    (hA : 0 < A.re)
    (hchain : d*A.re = A.im)
    (hsector : |A.im| ≤ L*A.re) :
    |d| ≤ L := by
  rw [← hchain, abs_mul,
    abs_of_pos hA] at hsector
  exact (mul_le_mul_iff_left₀ hA).mp hsector

#print axioms graph_denominator_ne_zero
#print axioms graphDensity_integrable
#print axioms verticalDensity_integrable
#print axioms graph_endpoint_width
#print axioms deformation_limit_of_graph_bounds
#print axioms phase_graph_slope_bound

end

end Nuttall.DeficitI.DeformationDensity

