module

public import Nuttall.DeficitICauchyCurvedRemainder
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set

/-- Curvature bound implies the tangent Lipschitz bound. -/
theorem cauchyArc_tangent_lipschitz
    {v b : ℝ → ℂ} {κ L s t : ℝ}
    (hs : s ∈ Icc 0 L)
    (ht : t ∈ Icc 0 L)
    (hv : ∀ x ∈ Icc 0 L, HasDerivAt v (b x) x)
    (hb : ∀ x ∈ Icc 0 L, ‖b x‖ ≤ κ) :
    ‖v t - v s‖ ≤ κ * |t - s| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (hv x hx).hasDerivWithinAt)
        hb hs ht

/-- Exact first- and second-order Taylor bounds,
using FTC on a fixed parameter interval [0,1].

No ordering assumption on s and t. -/
theorem cauchyArc_taylor_bounds
    {γ v b : ℝ → ℂ} {κ L s t : ℝ}
    (hs : s ∈ Icc 0 L)
    (ht : t ∈ Icc 0 L)
    (hγ : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x)
    (hv : ∀ x ∈ Icc 0 L, HasDerivAt v (b x) x)
    (hb : ∀ x ∈ Icc 0 L, ‖b x‖ ≤ κ) :
    ‖v t - v s‖ ≤ κ * |t - s| ∧
      ‖γ t - γ s - ((t - s : ℝ) : ℂ) * v s‖ ≤
        κ * (t - s) ^ 2 / 2 := by

  let u : ℝ := t - s

  let q : ℝ → ℝ :=
    fun θ => s + θ * u

  -- The whole affine segment stays inside the arc.
  have hseg (θ : ℝ) (hθ : θ ∈ Icc 0 1) :
      q θ ∈ Icc 0 L := by
    have hθ0 : 0 ≤ θ := hθ.1
    have hθ1 : θ ≤ 1 := hθ.2

    change s + θ * (t - s) ∈ Icc 0 L

    rw [show s + θ * (t - s) =
      (1 - θ) * s + θ * t by ring]

    constructor
    · exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr hθ1) hs.1)
        (mul_nonneg hθ0 ht.1)
    · calc
        _ ≤ (1 - θ) * L + θ * L :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              hs.2 (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left ht.2 hθ0)
        _ = _ := by ring

  have hq (θ : ℝ) :
      HasDerivAt q u θ := by
    simpa only [q, one_mul] using
      (((hasDerivAt_id' θ).mul_const u).const_add s)

  have hq0 : q 0 = s := by
    simp [q]

  have hq1 : q 1 = t := by
    dsimp [q, u]
    ring

  have htan (x : ℝ) (hx : x ∈ Icc 0 L) :
      ‖v x - v s‖ ≤ κ * |x - s| :=
    cauchyArc_tangent_lipschitz hs hx hv hb

  -- The signed parameter difference u is retained.
  let F : ℝ → ℂ :=
    fun θ => γ (q θ) - θ • (u • v s)

  let G : ℝ → ℂ :=
    fun θ => u • (v (q θ) - v s)

  have hD (θ : ℝ) (hθ : θ ∈ Icc 0 1) :
      HasDerivAt F (G θ) θ := by

    have h₁ :
        HasDerivAt (fun y => γ (q y))
          (u • v (q θ)) θ :=
      (hγ (q θ) (hseg θ hθ)).scomp θ (hq θ)

    have h₂ :
        HasDerivAt
          (fun y : ℝ => y • (u • v s))
          (u • v s) θ := by
      simpa only [one_smul] using
        (hasDerivAt_id' θ).smul_const (u • v s)

    simpa only [F, G, Pi.sub_def, smul_sub]
      using h₁.sub h₂

  -- Continuity of the derivative along the segment.
  have hvc : ContinuousOn v (Icc 0 L) :=
    fun x hx =>
      (hv x hx).continuousAt.continuousWithinAt

  have hqc : Continuous q := by
    dsimp [q]
    fun_prop

  have hvq :
      ContinuousOn (fun θ => v (q θ))
        (Icc (0 : ℝ) 1) :=
    hvc.comp' hqc.continuousOn
      (by
        intro θ hθ
        exact hseg θ hθ)

  have hGc : ContinuousOn G (Icc 0 1) := by
    change ContinuousOn
      ((fun _ : ℝ => u) •
        (fun θ : ℝ => v (q θ) - v s))
      (Icc 0 1)
    exact continuous_const.continuousOn.smul
      (hvq.sub continuous_const.continuousOn)

  have hFTC :
      (∫ θ in (0 : ℝ)..1, G θ) =
        F 1 - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro θ hθ
      exact hD θ
        (by simpa only [uIcc_of_le zero_le_one]
          using hθ)
    · exact hGc.intervalIntegrable_of_Icc zero_le_one

  have hEnds :
      F 1 - F 0 =
        γ t - γ s - (u : ℂ) * v s := by
    simp only [F, hq1, hq0, one_smul,
      zero_smul, sub_zero, Complex.real_smul, Complex.ofReal_zero, Complex.ofReal_one]
    <;> ring

  -- Pointwise integrable majorant κ u² θ.
  have hmajor (θ : ℝ) (hθ : θ ∈ Ioc 0 1) :
      ‖G θ‖ ≤ (κ * u ^ 2) * θ := by

    have hθ' : θ ∈ Icc 0 1 :=
      ⟨hθ.1.le, hθ.2⟩

    have hdif : |q θ - s| = θ * |u| := by
      have he : q θ - s = θ * u := by
        dsimp [q]
        ring
      rw [he, abs_mul, abs_of_nonneg hθ.1.le]

    have hT := htan (q θ) (hseg θ hθ')

    rw [hdif] at hT

    calc
      ‖G θ‖ = |u| * ‖v (q θ) - v s‖ := by
        simp only [G, Complex.real_smul,
          Complex.norm_mul, Complex.norm_real,
          Real.norm_eq_abs]

      _ ≤ |u| * (κ * (θ * |u|)) :=
        mul_le_mul_of_nonneg_left hT
          (abs_nonneg u)

      _ = κ * |u| ^ 2 * θ := by ring

      _ = _ := by rw [sq_abs]

  have hmc :
      Continuous (fun θ : ℝ =>
        (κ * u ^ 2) * θ) := by
    fun_prop

  have hnorm :=
    intervalIntegral.norm_integral_le_of_norm_le
      (f := G)
      (g := fun θ : ℝ => (κ * u ^ 2) * θ)
      (μ := volume)
      (a := 0) (b := 1)
      zero_le_one
      (Filter.Eventually.of_forall hmajor)
      (hmc.intervalIntegrable 0 1)

  have hInt :
      (∫ θ in (0 : ℝ)..1, (κ * u ^ 2) * θ) =
        κ * u ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul,
      integral_id] <;> ring

  rw [hFTC, hEnds, hInt] at hnorm

  exact ⟨htan t ht, hnorm⟩

/-- Normalized tangent error a. -/
def cauchyArcTangentError
    (v : ℝ → ℂ) (s t : ℝ) : ℂ :=
  (v t - v s) / v s

/-- Normalized chord remainder r. -/
def cauchyArcChordError
    (γ v : ℝ → ℂ) (s t : ℝ) : ℂ :=
  (γ t - γ s - ((t - s : ℝ) : ℂ) * v s) / v s

/-- Unit-speed normalization preserves both sharp
Taylor estimates. -/
theorem cauchyArc_normalized_taylor_bounds
    {γ v b : ℝ → ℂ} {κ L s t : ℝ}
    (hs : s ∈ Icc 0 L)
    (ht : t ∈ Icc 0 L)
    (hγ : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x)
    (hv : ∀ x ∈ Icc 0 L, HasDerivAt v (b x) x)
    (hb : ∀ x ∈ Icc 0 L, ‖b x‖ ≤ κ)
    (hunit : ∀ x ∈ Icc 0 L, ‖v x‖ = 1) :
    ‖cauchyArcTangentError v s t‖ ≤
        κ * |t - s| ∧
      ‖cauchyArcChordError γ v s t‖ ≤
        κ * (t - s) ^ 2 / 2 := by

  obtain ⟨hT, hR⟩ :=
    cauchyArc_taylor_bounds hs ht hγ hv hb

  constructor
  · rw [cauchyArcTangentError,
      Complex.norm_div, hunit s hs, div_one]
    exact hT
  · rw [cauchyArcChordError,
      Complex.norm_div, hunit s hs, div_one]
    exact hR

/-- The actual, unnormalized curved-minus-flat kernel
at the normal displacement i h v(s). -/
def cauchyArcPhysicalError
    (γ v : ℝ → ℂ) (s t h : ℝ) : ℂ :=
  v t /
      (γ t - γ s - (h : ℂ) * Complex.I * v s) -
    1 / cauchyArcNormalZ (t - s) h

/-- Connect the exact physical quotient to the already
verified algebraic remainder. -/
theorem cauchyArcPhysicalError_eq
    {γ v : ℝ → ℂ} {s t h : ℝ}
    (hv0 : v s ≠ 0)
    (hz : cauchyArcNormalZ (t - s) h ≠ 0)
    (hzr : cauchyArcNormalZ (t - s) h +
      cauchyArcChordError γ v s t ≠ 0) :
    γ t - γ s - (h : ℂ) * Complex.I * v s ≠ 0 ∧
      cauchyArcPhysicalError γ v s t h =
        cauchyArcError
          (cauchyArcTangentError v s t)
          (cauchyArcChordError γ v s t)
          (cauchyArcNormalZ (t - s) h) := by

  let a := cauchyArcTangentError v s t
  let r := cauchyArcChordError γ v s t
  let z := cauchyArcNormalZ (t - s) h

  have hz' : z ≠ 0 := hz
  have hzr' : z + r ≠ 0 := hzr

  have hnum :
      v t = v s * (1 + a) := by
    dsimp [a, cauchyArcTangentError]
    field_simp [hv0] <;> ring

  have hden :
      γ t - γ s - (h : ℂ) * Complex.I * v s =
        v s * (z + r) := by
    dsimp [z, r, cauchyArcNormalZ,
      cauchyArcChordError]
    field_simp [hv0] <;> ring

  have hquot :
      v t /
        (γ t - γ s - (h : ℂ) * Complex.I * v s) =
          (1 + a) / (z + r) := by
    calc
      _ = (v s * (1 + a)) / (v s * (z + r)) :=
        congrArg₂ (fun x y : ℂ => x / y)
          hnum hden
      _ = _ := by
        field_simp [hv0, hzr'] <;> ring

  constructor
  · rw [hden]
    exact mul_ne_zero hv0 hzr'
  · change
      v t /
        (γ t - γ s - (h : ℂ) * Complex.I * v s) -
          1 / z =
            cauchyArcError a r z
    rw [hquot]
    exact cauchyArcError_eq_sub hz' hzr'

/-- The complete pointwise short-arc estimate for the
actual physical kernel, for either sign of h and t-s.

All denominator nonvanishing is derived. -/
theorem cauchyArcPhysicalError_bounds
    {γ v b : ℝ → ℂ} {κ L s t : ℝ}
    (hκ : 0 ≤ κ)
    (hshort : κ * L ≤ 1)
    (hs : s ∈ Icc 0 L)
    (ht : t ∈ Icc 0 L)
    (hst : t ≠ s)
    (hγ : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x)
    (hv : ∀ x ∈ Icc 0 L, HasDerivAt v (b x) x)
    (hb : ∀ x ∈ Icc 0 L, ‖b x‖ ≤ κ)
    (hunit : ∀ x ∈ Icc 0 L, ‖v x‖ = 1)
    (h : ℝ) :
    γ t - γ s - (h : ℂ) * Complex.I * v s ≠ 0 ∧
      γ t - γ s ≠ 0 ∧
      ‖cauchyArcPhysicalError γ v s t h‖ ≤
        3 * κ ∧
      ‖cauchyArcPhysicalError γ v s t h -
        cauchyArcPhysicalError γ v s t 0‖ ≤
          7 * κ * |h| /
            ‖cauchyArcNormalZ (t - s) h‖ := by

  have hu : t - s ≠ 0 :=
    sub_ne_zero.mpr hst

  have hv0 : v s ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hunit s hs]
    exact zero_lt_one

  have hdist : |t - s| ≤ L := by
    apply abs_le.mpr
    constructor
    · linarith only [hs.2, ht.1]
    · linarith only [ht.2, hs.1]

  have hshort' : κ * |t - s| ≤ 1 :=
    (mul_le_mul_of_nonneg_left hdist hκ).trans
      hshort

  obtain ⟨ha, hr⟩ :=
    cauchyArc_normalized_taylor_bounds
      hs ht hγ hv hb hunit

  obtain ⟨hz, hzr, hwr, _, hB, hDiff⟩ :=
    cauchyArcError_normal_bounds
      (h := h) hκ hu ha hr hshort'

  have hzero :
      cauchyArcNormalZ (t - s) 0 =
        ((t - s : ℝ) : ℂ) := by
    simp [cauchyArcNormalZ]

  have hz0 :
      cauchyArcNormalZ (t - s) 0 ≠ 0 := by
    rw [hzero]
    exact Complex.ofReal_ne_zero.mpr hu

  have hzr0 :
      cauchyArcNormalZ (t - s) 0 +
        cauchyArcChordError γ v s t ≠ 0 := by
    rw [hzero]
    exact hwr

  obtain ⟨hd, hE⟩ :=
    cauchyArcPhysicalError_eq
      (γ := γ) (v := v)
      (s := s) (t := t) (h := h)
      hv0 hz hzr

  obtain ⟨hd0, hE0⟩ :=
    cauchyArcPhysicalError_eq
      (γ := γ) (v := v)
      (s := s) (t := t) (h := 0)
      hv0 hz0 hzr0

  have hchord : γ t - γ s ≠ 0 := by
    simpa using hd0

  refine ⟨hd, hchord, ?_, ?_⟩

  · rw [hE]
    exact hB

  · rw [hE, hE0, hzero]
    exact hDiff

end Nuttall.DeficitI

