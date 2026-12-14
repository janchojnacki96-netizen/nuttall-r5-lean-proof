import Nuttall.DeficitIIFirstModeNativeTestPartition
import Nuttall.DeficitIIFirstModeSpliceTestBudget
import Nuttall.DeficitICauchyActualCentralNativeUniformData
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.LensCommonCollar
open scoped BigOperators

noncomputable section

/-- Fixed splice speed from Part I.
    R₀ is selected before the physical rank. -/
def c75SpliceSpeed (Q : Scales) (R₀ : ℝ) : ℝ :=
  Q.U/Q.m +
    (2/d8AxisFixedWidth Q) *
      ((1+max (Q.c₁/Q.m) 1)*R₀) + 1

/-- The eight exact coefficients, with all
    multiplicities already accounted for. -/
def c75FamilyCoefficient
    (Q : Scales) (B dlo Vs Vc : ℝ) :
    C74Family → ℝ :=
  let V := d8LensTurnSpeedCap dlo
  let K := max 1 ((9/8:ℝ)*Q.V*Q.C₁)
  let D := V*Q.C₁+K
  let ω := d8AxisFixedWidth Q
  fun f => match f with
  | .circle => 1/(Real.pi*B^4)
  | .ray => 1/(3*Real.pi*B^2)
  | .upperShort => 8*D/(Real.pi^2*B^4)
  | .lowerShort => D/(8*Real.pi^2)
  | .upperParallel => 2*V/(Real.pi^2*Q.my*B^2)
  | .lowerParallel => 2*V*Q.upper/(9*Real.pi^2)
  | .splice => 3*Vs/(Real.pi^2*ω)
  | .central => Vc/(8*Real.pi^2*ω)

def c75FamilyWeight (e : ℝ) : C74Family → ℝ
  | .circle => e^2
  | .ray => 1/e^3
  | .upperShort => e^4
  | .lowerShort => e^8
  | .upperParallel => 1/e^2
  | .lowerParallel => 1
  | .splice => 1
  | .central => 1

private def c75ShiftedPower : C74Family → ℕ
  | .circle => 5
  | .ray => 0
  | .upperShort => 7
  | .lowerShort => 11
  | .upperParallel => 1
  | .lowerParallel => 3
  | .splice => 3
  | .central => 3

def c75FullConstant
    (Q : Scales) (B dlo Vs Vc : ℝ) : ℝ :=
  ∑ f : C74Family,
    c75FamilyCoefficient Q B dlo Vs Vc f

/-- Scalar absorption, independent of geometry. -/
theorem c75_family_weight_le
    {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (f : C74Family) :
    c75FamilyWeight e f ≤ 1/e^3 := by

  have hExact :
      c75FamilyWeight e f =
        e^(c75ShiftedPower f)/e^3 := by

    cases f <;>
      dsimp only [c75FamilyWeight,c75ShiftedPower] <;>
      field_simp [he.ne'] <;> ring

  rw [hExact]

  exact div_le_div_of_nonneg_right
    (by
      simpa only [one_pow] using (pow_le_pow_left₀ he.le he₁ (c75ShiftedPower f)))
    (pow_nonneg he.le 3)

/-- Exact two-bank norm identity.

    Used for upper parallel and central
    families, retaining all original fibres. -/
theorem c75_two_bank_test_norm_sq
    {ι : Bool → Type}
    [∀ right, Fintype (ι right)]
    (A : (Σ right, ι right) → CauchyAnalyticSource)
    (σ : (Σ right, ι right) → ℂ)
    (w : ℂ)
    (hw : ∀ i, w ∉ (A i).closedSource) :

    ‖c56ContourTest A σ w hw‖^2 =

      ∑ right : Bool,
        ‖c56ContourTest
          (fun k : ι right => A ⟨right,k⟩)
          (fun k : ι right => σ ⟨right,k⟩)
          w (fun k => hw ⟨right,k⟩)‖^2 := by

  classical

  rw [cauchyContourL2_norm_sq,
    Fintype.sum_sigma]

  apply Finset.sum_congr rfl
  intro right _
  rw [cauchyContourL2_norm_sq] <;> rfl

/-- C64 energy to the normalized C56 test.

    One central bank contributes at most
    Vc/(16π²ω). No new integral estimate. -/
theorem c75_central_energy_to_norm
    {ι : Type*} [Fintype ι]
    (A : ι → CauchyAnalyticSource)
    (σ : ι → ℂ) (w : ℂ)
    (hw : ∀ i, w ∉ (A i).closedSource)
    (hσ : ∀ i, ‖σ i‖ = 1)
    {d L Vc ω : ℝ}
    (hω : 0 < ω)
    (hVc : 0 < Vc)
    (hL : 0 ≤ L)
    (hd : 4*ω ≤ d)

    (hEnergy :
      (∑ i, ∫ s in (A i).support,
        ‖(A i).tangent s‖^2 /
          ‖(A i).point s-w‖^2)
      ≤ Vc*(d⁻¹-(d+L/Vc)⁻¹)) :

    ‖c56ContourTest A σ w hw‖^2 ≤
      Vc/(16*Real.pi^2*ω) := by

  have hd₀ : 0 < d :=
    (show 0 < 4*ω by positivity).trans_le hd

  have hInv : d⁻¹ ≤ (4*ω)⁻¹ := by

    rw [← one_div,← one_div]

    exact div_le_div_of_nonneg_left
      (by norm_num) (by positivity) hd

  have hRem : 0 ≤ (d+L/Vc)⁻¹ :=
    inv_nonneg.mpr
      (add_nonneg hd₀.le
        (div_nonneg hL hVc.le))

  rw [c67_contour_test_norm_sq_eq_energy
    A σ w hw hσ]

  calc
    _ ≤ (4*Real.pi^2)⁻¹ *
          (Vc*(d⁻¹-(d+L/Vc)⁻¹)) :=
      mul_le_mul_of_nonneg_left
        hEnergy (by positivity)

    _ ≤ (4*Real.pi^2)⁻¹ *
          (Vc*(4*ω)⁻¹) := by

      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hVc.le
      linarith only [hInv,hRem]

    _ = _ := by
      field_simp [Real.pi_ne_zero,hω.ne']
        <;> ring

/-- C75: exact C74 assembly followed by
    scalar absorption.

    All local receipts refer to restrictions
    of the SAME actual stop and C56 test.

    Q, dlo, R₀ and UC are fixed independently
    of the physical rank. -/
theorem c75_native_full_test_budget
    (Q : Scales)
    (B dlo R₀ : ℝ)
    {C E X : ℝ}
    (UC : D8CentralNativeUniformData C E X R₀)

    (hB : 0 < B)
    (hdlo : 0 < dlo)
    (hR₀ : 0 < R₀)

    (stop : D10ActualStoppedContour)
    (hQ : stop.Q = Q)
    (w : ℂ)
    (circle : Bool → ℝ)
    {e : ℝ}
    (he : 0 < e)
    (he₁ : e ≤ 1) :

    let Vs := c75SpliceSpeed Q R₀
    let Vc := UC.speedCap

    let A := d10StoppedSource
      stop.E stop.N stop.R

    let σ (i : D8StoppedArcIndex
        stop.E stop.N stop.R) : ℂ :=
      (d10StoppedOrientation
        (E := stop.E)
        (N := stop.N)
        (R := stop.R)
        circle
        (fun _ => d8StoppedLipParent_direction)
        i : ℝ)

    -- The eight precise local outputs,
    -- before any common-scale absorption.
    (∀ f : C74Family,

      ∃ hf : ∀ j : C74FamilyIndex stop f,
        w ∉ (A (c74NativeIndex stop f j)).closedSource,

        ‖c56ContourTest
          (fun j => A (c74NativeIndex stop f j))
          (fun j => σ (c74NativeIndex stop f j))
          w hf‖^2 ≤

          c75FamilyCoefficient stop.Q B dlo
            (c75SpliceSpeed stop.Q R₀) Vc f *
              c75FamilyWeight e f) →

    ∃ hw : ∀ i, w ∉ (A i).closedSource,

      -- Unabsorbed sum, retaining all eight scales.
      ‖c56ContourTest A σ w hw‖^2 ≤
        (∑ f : C74Family,
          c75FamilyCoefficient Q B dlo Vs Vc f *
            c75FamilyWeight e f) ∧

      -- Final common uniform constant.
      ‖c56ContourTest A σ w hw‖^2 ≤
        c75FullConstant Q B dlo Vs Vc/e^3 := by

  classical
  intro Vs Vc A σ hLocal

  have hω : 0 < d8AxisFixedWidth Q :=
    (d8AxisFixedWidth_admissible Q).1

  have hm := Q.m_pos
  have hmy := Q.my_pos
  have hQV := Q.V_pos
  have hQU := Q.U_pos
  have hc := Q.c₁_pos
  have hC := Q.C₁_nonneg

  have hV : 0 < d8LensTurnSpeedCap dlo := by
    unfold d8LensTurnSpeedCap
    positivity

  have hUpper : 0 < Q.upper := by
    unfold Scales.upper
    have ht₁ := Q.t₀_pos.trans Q.t₀_lt_t₁
    have hS := ht₁.trans Q.t₁_lt_S
    positivity

  have hVs : 0 < Vs := by
    unfold Vs c75SpliceSpeed
    positivity

  have hVc : 0 < Vc := UC.speedCap_pos

  have hCoeff (f : C74Family) :
      0 ≤ c75FamilyCoefficient Q B dlo Vs Vc f := by

    cases f <;>
      simp only [c75FamilyCoefficient] <;>
      positivity

  -- Choose only local exclusion proofs.
  -- No source, orientation or point is changed.
  choose hf hLocalBound using hLocal

  rw [hQ] at hLocalBound

  obtain ⟨hw,hExact⟩ :=
    c74_native_test_norm_sq_partition
      stop w circle hf

  have hRaw :
      ‖c56ContourTest A σ w hw‖^2 ≤
        (∑ f : C74Family,
          c75FamilyCoefficient Q B dlo Vs Vc f *
            c75FamilyWeight e f) := by

    rw [hExact]

    exact Finset.sum_le_sum
      (fun f _ => hLocalBound f)

  refine ⟨hw,hRaw,hRaw.trans ?_⟩

  calc
    _ ≤ ∑ f : C74Family,
          c75FamilyCoefficient Q B dlo Vs Vc f *
            (1/e^3) := by

      apply Finset.sum_le_sum

      intro f _

      exact mul_le_mul_of_nonneg_left
        (c75_family_weight_le he he₁ f)
        (hCoeff f)

    _ = _ := by
      rw [← Finset.sum_mul]
      unfold c75FullConstant
      ring

end
end Nuttall.DeficitII
