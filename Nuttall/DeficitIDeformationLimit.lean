import Nuttall.DeficitITruncatedDeformation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Nuttall.DeficitI.DeformationLimit

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.TruncatedDeformation
open scoped Interval Topology

noncomputable section

/-- Kernel estimate from any positive lower bound
for b²-y², retaining the actual pole clearance. -/
theorem kernel_bound
    {a b M σ x y p : ℝ} {w : ℂ}
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hx : x ≤ M)
    (hy : y ∈ Ioo (-b) b)
    (hp : 0 < p)
    (hpy : p ≤ b^2-y^2) :
    ‖deformationKernel a b w (cartPoint x y)‖ ≤
      1/(σ*Real.sqrt p) := by
  let z := cartPoint x y

  have hz : z.im ∈ Ioo (-b) b := by
    simpa [z] using hy

  have hg := (cutPoint_domain_gap
    hσ hM hx hy).2

  have hsq := (stripRoot_data (a := a) hz).1

  have hn : ‖stripRoot a b z‖^2 =
      ‖radicand a b z‖ := by
    simpa only [norm_pow] using
      congrArg (fun t : ℂ => ‖t‖) hsq

  have hre : (radicand a b z).re =
      (x-a)^2+b^2-y^2 := by
    simp [radicand, pow_two, Complex.mul_re,
      Complex.sub_re, Complex.sub_im, z]
    <;> ring

  have hl : p ≤ ‖stripRoot a b z‖^2 := calc
    p ≤ (radicand a b z).re := by
      rw [hre]
      nlinarith [sq_nonneg (x-a)]
    _ ≤ ‖radicand a b z‖ := Complex.re_le_norm _
    _ = _ := hn.symm

  have hr : Real.sqrt p ≤ ‖stripRoot a b z‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)]
      using Real.sqrt_le_sqrt hl

  unfold deformationKernel
  rw [norm_inv, ← one_div, norm_mul]

  apply one_div_le_one_div_of_le
    (mul_pos hσ (Real.sqrt_pos.mpr hp))

  calc
    _ = Real.sqrt p*σ := mul_comm _ _
    _ ≤ _ := mul_le_mul hr hg hσ.le
      (norm_nonneg _)

/-- Both orientations of a horizontal connector.
The actual length, not an assumed contour limit,
controls the integral. -/
theorem horizontal_connector_bound
    {a b M σ δ L x₁ x₂ y : ℝ} {w : ℂ}
    (hδ : 0 < δ)
    (hδb : δ < b)
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hx : max x₁ x₂ ≤ M)
    (hy : y ∈ Ioo (-b) b)
    (hyy : y^2 = (b-δ)^2)
    (hlen : |x₂-x₁| ≤ L*δ) :
    ‖∫ x in x₁..x₂,
      deformationKernel a b w (cartPoint x y)‖ ≤
      (L/(σ*Real.sqrt b))*Real.sqrt δ := by

  have hb : 0 < b := hδ.trans hδb

  have hp : b*δ ≤ b^2-y^2 := by
    rw [hyy]
    nlinarith [mul_nonneg hδ.le
      (sub_nonneg.mpr hδb.le)]

  have H :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x₁) (b := x₂)
      (C := 1/(σ*Real.sqrt (b*δ)))
      (f := fun x =>
        deformationKernel a b w (cartPoint x y))
      (fun x hx' =>
        kernel_bound hσ hM
          (hx'.2.trans hx) hy
          (mul_pos hb hδ) hp)

  refine H.trans ?_

  calc
    _ ≤ (1/(σ*Real.sqrt (b*δ)))*(L*δ) :=
      mul_le_mul_of_nonneg_left hlen
        (by positivity)
    _ = (1/(σ*(Real.sqrt b*Real.sqrt δ)))*
        (L*(Real.sqrt δ*Real.sqrt δ)) := by
      rw [Real.sqrt_mul hb.le,
        Real.mul_self_sqrt hδ.le]
    _ = _ := by
      field_simp [hσ.ne',
        (Real.sqrt_pos.mpr hb).ne',
        (Real.sqrt_pos.mpr hδ).ne'] <;> ring

def edgeEnvelope (b y : ℝ) : ℝ :=
  (y+b)^(-1/2 : ℝ) + (b-y)^(-1/2 : ℝ)

theorem edgeEnvelope_integrable (b : ℝ) :
    IntervalIntegrable (edgeEnvelope b)
      volume (-b) b := by
  have H : IntervalIntegrable
      (fun t : ℝ => t^(-1/2 : ℝ))
      volume 0 (2*b) :=
    intervalIntegral.intervalIntegrable_rpow'
      (by norm_num)

  have h₁ : IntervalIntegrable
      (fun y : ℝ => (y+b)^(-1/2 : ℝ))
      volume (-b) b := by
    simpa only [zero_sub,
      show 2*b-b=b by ring]
      using H.comp_add_right b

  have h₂ : IntervalIntegrable
      (fun y : ℝ => (b-y)^(-1/2 : ℝ))
      volume (-b) b := by
    simpa only [sub_zero,
      show b-2*b = -b by ring]
      using (H.comp_sub_left b).symm

  exact h₁.add h₂

/-- Full endpoint majorant. No integrability
of the contour kernel is assumed here. -/
theorem kernel_edge_bound
    {a b M σ x y : ℝ} {w : ℂ}
    (hb : 0 < b)
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hx : x ≤ M)
    (hy : y ∈ Ioo (-b) b) :
    ‖deformationKernel a b w (cartPoint x y)‖ ≤
      (1/(σ*Real.sqrt b))*edgeEnvelope b y := by

  let e : ℝ := if y ≤ 0 then y+b else b-y

  have he : 0 < e := by
    dsimp [e]
    split_ifs <;> linarith [hy.1, hy.2]

  have hep : b*e ≤ b^2-y^2 := by
    dsimp [e]
    split_ifs with h
    · nlinarith [mul_nonneg (neg_nonneg.mpr h)
        (show 0 ≤ y+b by linarith [hy.1])]
    · nlinarith [mul_nonneg (le_of_lt (lt_of_not_ge h))
        (show 0 ≤ b-y by linarith [hy.2])]

  have hE : e^(-1/2 : ℝ) ≤ edgeEnvelope b y := by
    unfold edgeEnvelope
    dsimp [e]
    split_ifs
    · exact le_add_of_nonneg_right
        (Real.rpow_nonneg (by linarith [hy.2]) _)
    · exact le_add_of_nonneg_left
        (Real.rpow_nonneg (by linarith [hy.1]) _)

  have hei : e^(-1/2 : ℝ) =
      (Real.sqrt e)⁻¹ := by
    rw [show (-1/2 : ℝ) = -(1/2 : ℝ) by ring,
      Real.rpow_neg he.le,
      ← Real.sqrt_eq_rpow]

  calc
    _ ≤ 1/(σ*Real.sqrt (b*e)) :=
      kernel_bound hσ hM hx hy
        (mul_pos hb he) hep
    _ = (1/(σ*Real.sqrt b))*e^(-1/2 : ℝ) := by
      rw [Real.sqrt_mul hb.le, hei]
      field_simp [hσ.ne',
        (Real.sqrt_pos.mpr hb).ne',
        (Real.sqrt_pos.mpr he).ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE
      (by positivity)

/-- Endpoint integrability is a consequence
of a locally continuous density and its majorant. -/
theorem integrable_of_edge_bound
    {b C : ℝ} {f : ℝ → ℂ}
    (hb : 0 < b)
    (hc : ContinuousOn f (Ioo (-b) b))
    (hbound : ∀ y ∈ Ioo (-b) b,
      ‖f y‖ ≤ C*edgeEnvelope b y) :
    IntervalIntegrable f volume (-b) b := by

  have hab : -b ≤ b := by linarith

  have hI :=
    intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume)
      (f := fun y => C*edgeEnvelope b y)
      hab

  have hmajor := hI.mp
    ((edgeEnvelope_integrable b).const_mul C)

  apply
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume)
      (f := f) hab).mpr

  refine hmajor.mono'
    (hc.aestronglyMeasurable measurableSet_Ioo) ?_

  filter_upwards [
    ae_restrict_mem
      (μ := volume)
      (measurableSet_Ioo :
        MeasurableSet (Ioo (-b) b))]
    with y hy

  exact hbound y hy

private theorem eventually_cut {b : ℝ}
    (hb : 0 < b) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo 0 b := by
  have h₁ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ :=
    self_mem_nhdsWithin
  have h₂ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < b :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)
  filter_upwards [h₁, h₂] with δ hpos hlt
  exact ⟨hpos, hlt⟩

/-- Both moving cutoffs tend to the genuine
full interval integral. -/
theorem cut_integral_tendsto
    {b : ℝ} {f : ℝ → ℂ}
    (hb : 0 < b)
    (hf : IntervalIntegrable f volume (-b) b) :
    Tendsto
      (fun δ : ℝ =>
        ∫ y in (-b+δ)..(b-δ), f y)
      (𝓝[>] (0:ℝ))
      (𝓝 (∫ y in (-b)..b, f y)) := by

  have hab : -b ≤ b := by linarith

  let P : ℝ → ℂ :=
    fun t => ∫ y in (-b)..t, f y

  have hP : ContinuousOn P (Icc (-b) b) := by
    simpa only [P, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval'
        hf left_mem_uIcc

  have hid : Tendsto (fun δ : ℝ => δ)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds

  have hl : Tendsto (fun δ : ℝ => -b+δ)
      (𝓝[>] (0:ℝ)) (𝓝 (-b)) := by
    simpa using
      (tendsto_const_nhds.add hid :
        Tendsto (fun δ : ℝ => -b+δ)
          (𝓝[>] (0:ℝ)) (𝓝 (-b+0)))

  have hh : Tendsto (fun δ : ℝ => b-δ)
      (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa using
      (tendsto_const_nhds.sub hid :
        Tendsto (fun δ : ℝ => b-δ)
          (𝓝[>] (0:ℝ)) (𝓝 (b-0)))

  have hL : Tendsto (fun δ : ℝ => -b+δ)
      (𝓝[>] (0:ℝ)) (𝓝[Icc (-b) b] (-b)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hl, ?_⟩
    filter_upwards [eventually_cut hb] with δ hδ
    exact ⟨by linarith [hδ.1],
      by linarith [hδ.2]⟩

  have hH : Tendsto (fun δ : ℝ => b-δ)
      (𝓝[>] (0:ℝ)) (𝓝[Icc (-b) b] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hh, ?_⟩
    filter_upwards [eventually_cut hb] with δ hδ
    exact ⟨by linarith [hδ.2],
      by linarith [hδ.1]⟩

  have HL := (hP (-b) ⟨le_rfl, hab⟩).tendsto.comp hL
  have HH := (hP b ⟨hab, le_rfl⟩).tendsto.comp hH

  have H := HH.sub HL

  have H' : Tendsto
      (fun δ : ℝ => P (b-δ)-P (-b+δ))
      (𝓝[>] (0:ℝ))
      (𝓝 (∫ y in (-b)..b, f y)) := by
    simpa [P, Function.comp_def] using H

  apply H'.congr'

  filter_upwards [eventually_cut hb] with δ hδ

  have hi₁ : IntervalIntegrable f volume
      (-b) (b-δ) := by
    apply hf.mono_set
    rw [uIcc_of_le hab,
      uIcc_of_le (by linarith [hδ.2])]
    intro y hy
    exact ⟨hy.1, by linarith [hy.2, hδ.1]⟩

  have hi₂ : IntervalIntegrable f volume
      (-b) (-b+δ) := by
    apply hf.mono_set
    rw [uIcc_of_le hab,
      uIcc_of_le (by linarith [hδ.1])]
    intro y hy
    exact ⟨hy.1, by linarith [hy.2, hδ.2]⟩

  exact intervalIntegral.integral_interval_sub_left
    hi₁ hi₂

/-- Limit of either endpoint connector. -/
theorem connector_tendsto_zero
    {b C : ℝ} {J : ℝ → ℂ}
    (hb : 0 < b)
    (hJ : ∀ δ ∈ Ioo 0 b,
      ‖J δ‖ ≤ C*Real.sqrt δ) :
    Tendsto J (𝓝[>] (0:ℝ)) (𝓝 0) := by

  apply squeeze_zero_norm'
    ((eventually_cut hb).mono hJ)

  have hS : Tendsto Real.sqrt
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).mono_left
        nhdsWithin_le_nhds

  simpa using
    (tendsto_const_nhds.mul hS :
      Tendsto (fun δ => C*Real.sqrt δ)
        (𝓝[>] (0:ℝ)) (𝓝 (C*0)))

/-- Final abstract limit of the four-cut identity.
The actual D5 graph is supplied separately. -/
theorem deformation_limit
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
    (hK : IntervalIntegrable
      (fun y => deformationKernel a b w
        (cartPoint (χ y) y) *
          ((χ' y : ℂ)+Complex.I))
      volume (-b) b)
    (hV : IntervalIntegrable
      (fun y => deformationKernel a b w
        (cartPoint a y)*Complex.I)
      volume (-b) b)
    (hends : ∀ δ ∈ Ioo 0 b,
      χ (-b+δ)-a ≤ L*δ ∧
      χ (b-δ)-a ≤ L*δ) :
    (∫ y in (-b)..b,
      deformationKernel a b w
        (cartPoint (χ y) y) *
          ((χ' y : ℂ)+Complex.I)) =
    ∫ y in (-b)..b,
      deformationKernel a b w
        (cartPoint a y)*Complex.I := by

  let G := deformationKernel a b w

  let K := fun δ : ℝ =>
    ∫ y in (-b+δ)..(b-δ),
      G (cartPoint (χ y) y)*((χ' y : ℂ)+Complex.I)

  let V := fun δ : ℝ =>
    ∫ y in (-b+δ)..(b-δ),
      G (cartPoint a y)*Complex.I

  let U := fun δ : ℝ =>
    ∫ x in χ (b-δ)..a, G (cartPoint x (b-δ))

  let D := fun δ : ℝ =>
    ∫ x in a..χ (-b+δ), G (cartPoint x (-b+δ))

  have hU0 : Tendsto U (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply connector_tendsto_zero hb
      (C := L/(σ*Real.sqrt b))
    intro δ hδ
    have hy : b-δ ∈ Ioo (-b) b :=
      ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    obtain ⟨ha, hm⟩ := hχ (b-δ) hy
    apply horizontal_connector_bound
      hδ.1 hδ.2 hσ hM
      (by rw [max_eq_left ha]; exact hm)
      hy rfl
    rw [abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith [(hends δ hδ).2]

  have hD0 : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply connector_tendsto_zero hb
      (C := L/(σ*Real.sqrt b))
    intro δ hδ
    have hy : -b+δ ∈ Ioo (-b) b :=
      ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    obtain ⟨ha, hm⟩ := hχ (-b+δ) hy
    apply horizontal_connector_bound
      hδ.1 hδ.2 hσ hM
      (by rw [max_eq_right ha]; exact hm)
      hy (by ring)
    rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    exact (hends δ hδ).1

  have hEq : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      K δ+U δ-V δ+D δ = 0 := by
    filter_upwards [eventually_cut hb] with δ hδ
    have hs : Icc (-b+δ) (b-δ) ⊆ Ioo (-b) b := by
      intro y hy
      exact ⟨by linarith [hy.1, hδ.1],
        by linarith [hy.2, hδ.1]⟩
    exact four_cut_paths hδ.1 hδ.2 hσ hM
      (fun y hy => hχ y (hs hy))
      (fun y hy => hd y (hs hy))
      (hc.mono hs)

  have HK := cut_integral_tendsto hb hK
  have HV := cut_integral_tendsto hb hV

  have H := ((HK.add hU0).sub HV).add hD0

  have H0 : Tendsto
      (fun δ => K δ+U δ-V δ+D δ)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hEq.mono fun _ h => h.symm)

  have HE := tendsto_nhds_unique H H0
  simp only [add_zero] at HE
  exact sub_eq_zero.mp HE

#print axioms horizontal_connector_bound
#print axioms kernel_edge_bound
#print axioms integrable_of_edge_bound
#print axioms cut_integral_tendsto
#print axioms connector_tendsto_zero
#print axioms deformation_limit

end

end Nuttall.DeficitI.DeformationLimit

