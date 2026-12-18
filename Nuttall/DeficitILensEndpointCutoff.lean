import Nuttall.DeficitILensEndpointAngles
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

namespace Nuttall.DeficitI.LensEndpointAngles

open Set
open scoped ContDiff

noncomputable section

private def clamp01 (s : ℝ) : ℝ :=
  max 0 (min 1 s)

private theorem clamp01_range (s : ℝ) :
    clamp01 s ∈ Icc 0 1 := by
  unfold clamp01
  exact ⟨le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩

private theorem clamp01_left
    {s : ℝ} (hs : s ≤ 0) :
    clamp01 s = 0 := by
  unfold clamp01
  rw [min_eq_right (by linarith : s ≤ 1),
    max_eq_left hs]

private theorem clamp01_middle
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    clamp01 s = s := by
  unfold clamp01
  rw [min_eq_right hs.2, max_eq_right hs.1]

private theorem clamp01_right
    {s : ℝ} (hs : 1 ≤ s) :
    clamp01 s = 1 := by
  unfold clamp01
  rw [min_eq_left hs,
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

private theorem clamp01_continuous :
    Continuous clamp01 :=
  continuous_const.max
    (continuous_const.min continuous_id)

/-- Derivative gluing across the two ends of
the clamped interval.

The vanishing derivative, not differentiability
of clamp01 itself, justifies the endpoint step. -/
private theorem hasDerivAt_clamped
    (p dp : ℝ → ℝ)
    (hd : ∀ s, HasDerivAt p (dp s) s)
    (h0 : dp 0 = 0)
    (h1 : dp 1 = 0)
    (s : ℝ) :

    HasDerivAt
      (fun x => p (clamp01 x))
      (dp (clamp01 s)) s := by

  let f : ℝ → ℝ := fun x => p (clamp01 x)

  have hpiece
      (A : Set ℝ)
      (hA : IsClosed A)
      (g : ℝ → ℝ)
      (heq : ∀ x ∈ A, f x = g x)
      (hder : s ∈ A →
        HasDerivAt g (dp (clamp01 s)) s) :

      HasDerivWithinAt f
        (dp (clamp01 s)) A s := by

    by_cases hs : s ∈ A

    · exact (hder hs).hasDerivWithinAt
        |>.congr_of_mem heq hs

    · exact HasFDerivWithinAt.of_notMem_closure
        (by simpa only [hA.closure_eq] using hs)

  have hL :=
    hpiece (Iic 0) isClosed_Iic
      (fun _ => p 0)
      (by
        intro x hx
        simp only [f, clamp01_left hx])
      (by
        intro hs
        rw [clamp01_left hs, h0]
        exact hasDerivAt_const _ _)

  have hM :=
    hpiece (Icc 0 1) isClosed_Icc p
      (by
        intro x hx
        simp only [f, clamp01_middle hx])
      (by
        intro hs
        rw [clamp01_middle hs]
        exact hd s)

  have hR :=
    hpiece (Ici 1) isClosed_Ici
      (fun _ => p 1)
      (by
        intro x hx
        simp only [f, clamp01_right hx])
      (by
        intro hs
        rw [clamp01_right hs, h1]
        exact hasDerivAt_const _ _)

  have hcover :
      (Iic (0 : ℝ) ∪ Icc 0 1) ∪ Ici 1 =
        univ := by

    apply Set.eq_univ_of_forall
    intro x

    by_cases hx : x ≤ 0

    · exact Or.inl (Or.inl hx)

    · by_cases hy : 1 ≤ x

      · exact Or.inr hy

      · exact Or.inl (Or.inr
          ⟨le_of_not_ge hx, le_of_not_ge hy⟩)

  have H := (hL.union hM).union hR

  rw [hcover] at H

  exact hasDerivWithinAt_univ.mp H

/-! The quintic and its exact derivatives. -/

def cutoffPoly (s : ℝ) : ℝ :=
  10*s^3-15*s^4+6*s^5

def cutoffPolyD (s : ℝ) : ℝ :=
  30*(s*(1-s))^2

def cutoffPolyDD (s : ℝ) : ℝ :=
  60*(s*(1-s))*(1-2*s)

private theorem cutoffPoly_hasDerivAt (s : ℝ) :
    HasDerivAt cutoffPoly (cutoffPolyD s) s := by

  have h := hasDerivAt_id' s

  convert
    (((h.pow 3).const_mul 10).sub
      ((h.pow 4).const_mul 15)).add
        ((h.pow 5).const_mul 6)
      using 1
  · funext x
    change 10*x^3-15*x^4+6*x^5 = 10*x^3-15*x^4+6*x^5
    rfl
  · norm_num [cutoffPolyD]
    ring

private theorem cutoffPolyD_hasDerivAt (s : ℝ) :
    HasDerivAt cutoffPolyD (cutoffPolyDD s) s := by

  have h := hasDerivAt_id' s

  have H :=
    (((h.mul
      (HasDerivAt.const_sub 1 h)).pow 2).const_mul 30)

  convert H using 1
  · funext x
    rfl
  · norm_num [cutoffPolyDD, Pi.mul_apply]
    ring

def unitCutoff (s : ℝ) : ℝ :=
  cutoffPoly (clamp01 s)

def unitCutoffD (s : ℝ) : ℝ :=
  cutoffPolyD (clamp01 s)

def unitCutoffDD (s : ℝ) : ℝ :=
  cutoffPolyDD (clamp01 s)

theorem unitCutoff_hasDerivAt (s : ℝ) :
    HasDerivAt unitCutoff (unitCutoffD s) s :=
  hasDerivAt_clamped
    cutoffPoly cutoffPolyD cutoffPoly_hasDerivAt
    (by norm_num [cutoffPolyD])
    (by norm_num [cutoffPolyD]) s

theorem unitCutoffD_hasDerivAt (s : ℝ) :
    HasDerivAt unitCutoffD (unitCutoffDD s) s :=
  hasDerivAt_clamped
    cutoffPolyD cutoffPolyDD
    cutoffPolyD_hasDerivAt
    (by norm_num [cutoffPolyDD])
    (by norm_num [cutoffPolyDD]) s

/-- Global C², including both joining points. -/
theorem unitCutoff_contDiff :
    ContDiff ℝ 2 unitCutoff := by

  have hc : Continuous unitCutoffDD := by

    have hp : Continuous cutoffPolyDD := by
      unfold cutoffPolyDD
      fun_prop

    exact hp.comp clamp01_continuous

  have hD : ContDiff ℝ 1 unitCutoffD := by

    apply contDiff_one_iff_deriv.mpr

    refine ⟨
      fun s => (unitCutoffD_hasDerivAt s).differentiableAt, ?_⟩

    rw [show deriv unitCutoffD = unitCutoffDD
      from funext
        (fun s => (unitCutoffD_hasDerivAt s).deriv)]

    exact hc

  rw [show (2 : ℕ∞ω) = 1+1 by norm_num,
    contDiff_succ_iff_deriv]

  refine ⟨
    fun s => (unitCutoff_hasDerivAt s).differentiableAt,
    by simp, ?_⟩

  rw [show deriv unitCutoff = unitCutoffD
    from funext
      (fun s => (unitCutoff_hasDerivAt s).deriv)]

  exact hD

/-- The factor s(1-s) lies in [0,1/4]. -/
private theorem clamp_product_bounds (s : ℝ) :
    0 ≤ clamp01 s*(1-clamp01 s) ∧
    clamp01 s*(1-clamp01 s) ≤ 1/4 := by

  obtain ⟨h0,h1⟩ := clamp01_range s

  exact ⟨
    mul_nonneg h0 (sub_nonneg.mpr h1),
    by nlinarith [sq_nonneg (clamp01 s-1/2)]⟩

theorem unitCutoffD_bounds (s : ℝ) :
    0 ≤ unitCutoffD s ∧ unitCutoffD s ≤ 2 := by

  obtain ⟨h0,h1⟩ := clamp_product_bounds s

  have hs :=
    (sq_le_sq₀ h0
      (by norm_num : (0 : ℝ) ≤ 1/4)).mpr h1

  unfold unitCutoffD cutoffPolyD

  constructor

  · positivity

  · nlinarith only [hs]

theorem unitCutoffDD_bound (s : ℝ) :
    |unitCutoffDD s| ≤ 15 := by

  obtain ⟨h0,h1⟩ := clamp_product_bounds s
  obtain ⟨hu0,hu1⟩ := clamp01_range s

  have ha : |1-2*clamp01 s| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩

  unfold unitCutoffDD cutoffPolyDD

  rw [abs_mul, abs_of_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 60)
      h0)]

  calc
    _ ≤ (60*(1/4 : ℝ))*1 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left h1
          (by norm_num))
        ha (abs_nonneg _) (by norm_num)

    _ = _ := by norm_num

theorem unitCutoff_monotone :
    Monotone unitCutoff :=
  monotone_of_deriv_nonneg
    (fun s => (unitCutoff_hasDerivAt s).differentiableAt)
    (fun s => by
      rw [(unitCutoff_hasDerivAt s).deriv]
      exact (unitCutoffD_bounds s).1)

theorem unitCutoff_range (s : ℝ) :
    0 ≤ unitCutoff s ∧ unitCutoff s ≤ 1 := by

  have h0 : unitCutoff 0 = 0 := by
    norm_num [unitCutoff, cutoffPoly, clamp01]

  have h1 : unitCutoff 1 = 1 := by
    norm_num [unitCutoff, cutoffPoly, clamp01]

  have hs := clamp01_range s

  have heq : unitCutoff (clamp01 s) =
      unitCutoff s := by
    unfold unitCutoff
    rw [clamp01_middle hs]

  exact ⟨
    by simpa only [h0, heq] using
      unitCutoff_monotone hs.1,
    by simpa only [h1, heq] using
      unitCutoff_monotone hs.2⟩

/-! Physical scaling of the transition. -/

def lensCutoff (ρ C₁ r : ℝ) : ℝ :=
  unitCutoff ((r-C₁*ρ)/(C₁*ρ))

def lensCutoffD (ρ C₁ r : ℝ) : ℝ :=
  unitCutoffD ((r-C₁*ρ)/(C₁*ρ))/(C₁*ρ)

def lensCutoffDD (ρ C₁ r : ℝ) : ℝ :=
  unitCutoffDD ((r-C₁*ρ)/(C₁*ρ))/(C₁*ρ)^2

theorem lensCutoff_hasDerivAt
    (ρ C₁ r : ℝ) :

    HasDerivAt (lensCutoff ρ C₁)
      (lensCutoffD ρ C₁ r) r := by

  have h :=
    ((hasDerivAt_id' r).sub_const
      (C₁*ρ)).div_const (C₁*ρ)

  change HasDerivAt (fun x => unitCutoff ((x-C₁*ρ)/(C₁*ρ))) _ r
  simpa only [lensCutoffD, Function.comp_def, id_eq, div_eq_mul_inv, one_mul]
    using
      (unitCutoff_hasDerivAt
        ((r-C₁*ρ)/(C₁*ρ))).comp r h

theorem lensCutoffD_hasDerivAt
    (ρ C₁ r : ℝ)
    (hd : 0 < C₁*ρ) :

    HasDerivAt (lensCutoffD ρ C₁)
      (lensCutoffDD ρ C₁ r) r := by

  have h :=
    ((hasDerivAt_id' r).sub_const
      (C₁*ρ)).div_const (C₁*ρ)

  have H :=
    ((unitCutoffD_hasDerivAt
      ((r-C₁*ρ)/(C₁*ρ))).comp r h).div_const (C₁*ρ)

  convert H using 1
  · rfl
  · simp only [lensCutoffDD]
    field_simp [hd.ne'] <;> ring

theorem lensCutoff_contDiff (ρ C₁ : ℝ) :
    ContDiff ℝ 2 (lensCutoff ρ C₁) := by

  exact unitCutoff_contDiff.comp
    (by fun_prop :
      ContDiff ℝ 2
        (fun r : ℝ => (r-C₁*ρ)/(C₁*ρ)))

/-- The derivative budgets are global. -/
theorem lensCutoff_bounds
    (ρ C₁ r : ℝ)
    (hd : 0 < C₁*ρ) :

    (0 ≤ lensCutoff ρ C₁ r ∧
      lensCutoff ρ C₁ r ≤ 1) ∧

    (0 ≤ lensCutoffD ρ C₁ r ∧
      lensCutoffD ρ C₁ r ≤ 2/(C₁*ρ)) ∧

    |lensCutoffDD ρ C₁ r| ≤ 15/(C₁*ρ)^2 := by

  obtain ⟨h0,h1⟩ :=
    unitCutoffD_bounds ((r-C₁*ρ)/(C₁*ρ))

  refine ⟨unitCutoff_range _, ⟨?_, ?_⟩, ?_⟩

  · exact div_nonneg h0 hd.le

  · exact div_le_div_of_nonneg_right h1 hd.le

  · unfold lensCutoffDD

    rw [abs_div, abs_of_nonneg (sq_nonneg (C₁*ρ))]

    exact div_le_div_of_nonneg_right
      (unitCutoffDD_bound _) (sq_nonneg _)

/-- Constant continuation to the left,
including the two vanishing derivatives. -/
theorem lensCutoff_left
    (ρ C₁ r : ℝ)
    (hd : 0 < C₁*ρ)
    (hr : r ≤ C₁*ρ) :

    lensCutoff ρ C₁ r = 0 ∧
    lensCutoffD ρ C₁ r = 0 ∧
    lensCutoffDD ρ C₁ r = 0 := by

  have hs : (r-C₁*ρ)/(C₁*ρ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hr) hd.le

  norm_num [lensCutoff, lensCutoffD,
    lensCutoffDD, unitCutoff, unitCutoffD,
    unitCutoffDD, clamp01_left hs,
    cutoffPoly, cutoffPolyD, cutoffPolyDD]

/-- Constant continuation to the right,
including the two vanishing derivatives. -/
theorem lensCutoff_right
    (ρ C₁ r : ℝ)
    (hd : 0 < C₁*ρ)
    (hr : 2*(C₁*ρ) ≤ r) :

    lensCutoff ρ C₁ r = 1 ∧
    lensCutoffD ρ C₁ r = 0 ∧
    lensCutoffDD ρ C₁ r = 0 := by

  have hs : 1 ≤ (r-C₁*ρ)/(C₁*ρ) :=
    (le_div_iff₀ hd).mpr (by linarith)

  norm_num [lensCutoff, lensCutoffD,
    lensCutoffDD, unitCutoff, unitCutoffD,
    unitCutoffDD, clamp01_right hs,
    cutoffPoly, cutoffPolyD, cutoffPolyDD]

/-! Reuse the actual previously defined curve. -/

def lensTransition
    (ρ c₁ C₁ : ℝ) (upper : Bool)
    (r : ℝ) : ℂ :=
  lensPoint r upper
    (lensBlend ρ c₁ r (lensCutoff ρ C₁ r))

/-- Both interpolated chart curves are C².

The arcsin argument stays strictly within
its smoothness interval. -/
theorem lensTransition_contDiffOn
    (ρ c₁ C₁ : ℝ) (upper : Bool)
    (hρ : 0 < ρ)
    (hc : 0 < c₁)
    (hC : 0 < C₁)
    (hsmall : 2*c₁ ≤ C₁) :

    ContDiffOn ℝ 2
      (lensTransition ρ c₁ C₁ upper)
      (Ici (C₁*ρ)) := by

  intro r hr

  have hr' : C₁*ρ ≤ r := hr

  have hrpos : 0 < r :=
    (mul_pos hC hρ).trans_le hr'

  have hx : 0 < c₁*ρ/r :=
    div_pos (mul_pos hc hρ) hrpos

  have hx₂ : c₁*ρ/r ≤ 1/2 := by

    apply (div_le_iff₀ hrpos).mpr

    have H :=
      mul_le_mul_of_nonneg_right hsmall hρ.le

    linarith

  have hratio :
      ContDiffAt ℝ 2
        (fun x : ℝ => c₁*ρ/x) r := by

    fun_prop (disch := exact hrpos.ne')

  have hb :
      ContDiffAt ℝ 2
        (fun x : ℝ => Real.arcsin (c₁*ρ/x)) r :=

    (Real.contDiffAt_arcsin
      (by linarith : c₁*ρ/r ≠ -1)
      (by linarith : c₁*ρ/r ≠ 1)).comp r hratio

  have ht :
      ContDiffAt ℝ 2 (lensCutoff ρ C₁) r :=
    (lensCutoff_contDiff ρ C₁).contDiffAt

  have ha :
      ContDiffAt ℝ 2
        (fun x =>
          lensBlend ρ c₁ x
            (lensCutoff ρ C₁ x)) r := by

    unfold lensBlend
    fun_prop

  let θ : ℝ → ℝ := fun x =>
    lensAngle upper
      (lensBlend ρ c₁ x (lensCutoff ρ C₁ x))

  have hθ : ContDiffAt ℝ 2 θ r := by

    dsimp [θ]

    cases upper <;>
      simp only [lensAngle, Bool.false_eq_true,
        if_false, if_true] <;> fun_prop

  have hcos :
      ContDiffAt ℝ 2
        (fun x : ℝ => (Real.cos (θ x) : ℂ)) r :=

    Complex.ofRealCLM.contDiff.contDiffAt.comp r
      (Real.contDiff_cos.contDiffAt.comp r hθ)

  have hsin :
      ContDiffAt ℝ 2
        (fun x : ℝ => (Real.sin (θ x) : ℂ)) r :=

    Complex.ofRealCLM.contDiff.contDiffAt.comp r
      (Real.contDiff_sin.contDiffAt.comp r hθ)

  have hcast :
      ContDiffAt ℝ 2
        (fun x : ℝ => (x : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt

  have H :
      ContDiffAt ℝ 2
        (lensTransition ρ c₁ C₁ upper) r :=

    hcast.mul
      (hcos.add
        (hsin.mul
          (contDiffAt_const (c := Complex.I))))

  exact H.contDiffWithinAt

end

end Nuttall.DeficitI.LensEndpointAngles

#print axioms Nuttall.DeficitI.LensEndpointAngles.unitCutoff_contDiff
#print axioms Nuttall.DeficitI.LensEndpointAngles.lensCutoff_hasDerivAt
#print axioms Nuttall.DeficitI.LensEndpointAngles.lensCutoffD_hasDerivAt
#print axioms Nuttall.DeficitI.LensEndpointAngles.lensCutoff_bounds
#print axioms Nuttall.DeficitI.LensEndpointAngles.lensCutoff_left
#print axioms Nuttall.DeficitI.LensEndpointAngles.lensCutoff_right
#print axioms Nuttall.DeficitI.LensEndpointAngles.lensTransition_contDiffOn

