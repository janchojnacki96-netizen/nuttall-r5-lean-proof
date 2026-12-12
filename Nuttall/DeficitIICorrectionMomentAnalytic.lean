import Nuttall.DeficitIIFirstModeAnalytic
import Nuttall.DeficitICauchyRayScaledMellinAdapter
import Nuttall.DeficitIPhysicalMomentPrimitive
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.TruncatedDeformation
open scoped Interval Topology

noncomputable section

set_option autoImplicit false

/-- Literal moment integrand for the correction
    alone, not the full Mellin weight. -/
def correctionMomentIntegrand
    (q j : ℕ) (d ε : ℝ) (w : ℂ) : ℂ :=
  w^j * firstModeWeight q d ε w *
    dirichletTail d w

/-- Analyticity on the actual Dirichlet
    convergence half-plane. -/
theorem correctionMoment_analyticOnNhd
    {d : ℝ} (hd : 0 < d)
    (q j : ℕ) (ε : ℝ) :
    AnalyticOnNhd ℂ
      (correctionMomentIntegrand q j d ε)
      {w : ℂ | 1 < d*w.re} := by

  intro w hw

  change 1 < d*w.re at hw

  have hopen :
      IsOpen {z : ℂ | 1 < d*z.re} :=
    isOpen_lt continuous_const
      (continuous_const.mul Complex.continuous_re)

  have hwpos : 0 < w.re := by
    by_contra! H
    have H' :=
      mul_nonpos_of_nonneg_of_nonpos hd.le H
    linarith only [hw, H']

  have hslit : w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hwpos)

  have hM :
      AnalyticOnNhd ℂ mellinZ
        {z : ℂ | 1 < z.re} := by
    unfold mellinZ
    simpa only [dirichletTerm] using cauchyRay_mellinZ_analyticOnNhd

  have hscaled :
      1 < ((d:ℂ)*w).re := by
    simpa [Complex.mul_re] using hw

  have hlin : AnalyticAt ℂ
      (fun z : ℂ => (d:ℂ)*z) w :=
    by fun_prop

  have hZ : AnalyticAt ℂ
      (fun z : ℂ => mellinZ ((d:ℂ)*z)) w := by
    exact (hM _ hscaled).comp
      (f := fun z : ℂ => (d:ℂ)*z) hlin

  have hJ : AnalyticAt ℂ (dirichletTail d) w := by
    have hA : AnalyticAt ℂ
        (fun z : ℂ => mellinZ ((d:ℂ)*z)-1) w :=
      hZ.sub analyticAt_const

    apply hA.congr

    filter_upwards
      [hopen.mem_nhds hw] with z hz

    change 1 < d*z.re at hz

    rw [mellinZ_eq_one_add_tail hz]

    ring

  have hF :=
    firstModeWeight_analyticOnNhd_slitPlane
      hd q ε w hslit

  have hp :
      AnalyticAt ℂ (fun z : ℂ => z^j) w :=
    by fun_prop

  unfold correctionMomentIntegrand

  exact (hp.mul hF).mul hJ

/-- On the old numerical Mellin domain,
    the correction is dominated by the full
    normalized weight.

    No division by zeta is necessary. -/
theorem correctionMoment_norm_le_full
    {q : ℕ} (hq : 0 < q)
    (t : ℝ) (j : ℕ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    {w : ℂ} :
    let ε :=
      (mellinW q (Real.pi*Real.exp (4*t))
        hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*w.re →
      ‖correctionMomentIntegrand q j d ε w‖ ≤
        ‖w^j*scaledMellinWeight q t d w‖ := by

  intro ε d hw

  have he : 0 < ε :=
    inv_pos.mpr (mellinW_spec hq hX).1

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hd : 0 < d := by
    dsimp [d]
    positivity

  have hdom : 1 < d*w.re := by
    linarith only [hw]

  have hz : 1 < ((d:ℂ)*w).re := by
    simpa [Complex.mul_re] using hdom

  have hZ :
      zetaFactor d w = 1+dirichletTail d w := by

    unfold zetaFactor

    rw [← mellinZ_eq_riemannZeta hz,
      mellinZ_eq_one_add_tail hdom]

  have hJ :
      ‖dirichletTail d w‖ ≤ 1/2 := by

    have H := (physical_factor_data hd hw).2.2.1

    rw [hZ,
      show 1+dirichletTail d w-1 =
        dirichletTail d w by ring] at H

    exact H

  have htriangle :
      (1:ℝ) ≤
        ‖1+dirichletTail d w‖ +
          ‖dirichletTail d w‖ := by

    have H := norm_sub_le
      (1+dirichletTail d w)
      (dirichletTail d w)

    rw [show
      1+dirichletTail d w-dirichletTail d w =
        (1:ℂ) by ring, norm_one] at H

    exact H

  have hcomp :
      ‖dirichletTail d w‖ ≤
        ‖1+dirichletTail d w‖ := by
    linarith only [hJ, htriangle]

  have hraw :
      scaledMellinWeight q t d w =
        firstModeWeight q d ε w *
          (1+dirichletTail d w) :=

    (scaledMellinWeight_eq_physical_exp
      (w := w) hq t hX hw).trans
        (fullWeight_eq_firstMode_mul
          (q := q) (ε := ε) hd hw)

  unfold correctionMomentIntegrand

  calc
    _ =
      ‖w^j*firstModeWeight q d ε w‖ *
        ‖dirichletTail d w‖ :=
      norm_mul _ _

    _ ≤
      ‖w^j*firstModeWeight q d ε w‖ *
        ‖1+dirichletTail d w‖ :=
      mul_le_mul_of_nonneg_left
        hcomp (norm_nonneg _)

    _ =
      ‖(w^j*firstModeWeight q d ε w) *
        (1+dirichletTail d w)‖ :=
      (norm_mul _ _).symm

    _ = _ := by
      rw [mul_assoc, ← hraw]

/-- Existing physical Mellin strip estimate,
    transferred to the literal correction. -/
theorem correctionMoment_strip_bound
    {q : ℕ} (hq : 0 < q)
    (t : ℝ) (j : ℕ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    {o : ℂ} {r : ℝ}
    (hr : 0 < r) :
    let ε :=
      (mellinW q (Real.pi*Real.exp (4*t))
        hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*(o.re-r) →
      ∃ A : ℝ, 0 ≤ A ∧
        ∀ w : ℂ, |w.re-o.re| ≤ r →
          1 ≤ |w.im| →
          ‖correctionMomentIntegrand q j d ε w‖
            ≤ A/|w.im|^2 := by

  intro ε d hguard

  have he : 0 < ε :=
    inv_pos.mpr (mellinW_spec hq hX).1

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hd : 0 < d := by
    dsimp [d]
    positivity

  have hc : 1 < d*(o.re-r) := by
    linarith only [hguard]

  obtain ⟨_, A, hA, H⟩ :=
    cauchyRay_scaledMellinWeight_weighted_strip
      (1:Polynomial ℂ) j q t
      (o := o) hd hr hc

  refine ⟨A, hA, ?_⟩

  intro w hw hy

  have hre : o.re-r ≤ w.re := by
    linarith only [(abs_le.mp hw).1]

  have hlarge : 128 ≤ d*w.re :=
    hguard.trans
      (mul_le_mul_of_nonneg_left hre hd.le)

  apply (correctionMoment_norm_le_full
    (w := w) hq t j hX hlarge).trans

  simpa only [Polynomial.eval_one, mul_one]
    using H w hw hy

/-- Explicit decay of a horizontal connector.
    Applies to either orientation and either
    sign of its height. -/
theorem correction_horizontal_cap
    {G : ℂ → ℂ}
    {x₀ x₁ y A : ℝ}
    (hbound : ∀ x ∈ uIcc x₀ x₁,
      ‖G (cartPoint x y)‖ ≤ A/|y|^2) :
    ‖∫ x in x₀..x₁, G (cartPoint x y)‖ ≤
      A*|x₁-x₀|/|y|^2 := by

  have H :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => G (cartPoint x y))
      (a := x₀) (b := x₁)
      (C := A/|y|^2)
      (fun x hx =>
        hbound x (uIoc_subset_uIcc hx))

  exact H.trans_eq (by ring)

/-- A common primitive on a disk containing
    the whole finite deformation rectangle.

    The disk remains strictly inside the
    Dirichlet convergence half-plane. -/
theorem correctionMoment_primitive_box
    {d l r T : ℝ}
    (hd : 0 < d)
    (hl : 1 < d*l)
    (hlr : l ≤ r)
    (hT : 0 ≤ T)
    (q j : ℕ) (ε : ℝ) :
    ∃ U : Set ℂ, ∃ P : ℂ → ℂ,
      {z : ℂ |
        z.re ∈ Icc l r ∧
        z.im ∈ Icc (-T) T} ⊆ U ∧
      U ⊆ {z : ℂ | 1 < d*z.re} ∧
      ∀ z ∈ U,
        HasDerivAt P
          (correctionMomentIntegrand q j d ε z) z := by

  have hc : 1/d < l :=
    (div_lt_iff₀ hd).mpr
      (by simpa only [mul_comm] using hl)

  obtain ⟨L, R, hbox, hball⟩ :=
    physicalMoment_box_subset_ball_in_halfPlane
      hc hlr hT

  have hdisk :
      Metric.ball (L:ℂ) R ⊆
        {z : ℂ | 1 < d*z.re} := by

    intro z hz

    have H : 1/d < z.re := hball hz

    change 1 < d*z.re

    simpa only [mul_comm] using
      (div_lt_iff₀ hd).mp H

  have hF :=
    (correctionMoment_analyticOnNhd
      hd q j ε).differentiableOn

  obtain ⟨P, hP⟩ :=
    (hF.mono hdisk).isExactOn_ball

  exact ⟨Metric.ball (L:ℂ) R,
    P, hbox, hdisk, hP⟩

end
end Nuttall.DeficitII
