import Nuttall.CentralOrthantMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Nuttall.DeficitI

open MeasureTheory Set
open scoped BigOperators

/-- Exact slope condition for the fixed large-X cutoff. -/
theorem large_tail_slope_1400
    {q : ℕ} {X : ℝ}
    (hq : 12 ≤ q)
    (hX : 1400*(q:ℝ) ≤ X) :
    12*(q:ℝ)+1 ≤
      4*X*Real.exp (4*(17/50:ℝ)) := by
  have hqR : (12:ℝ) ≤ (q:ℝ) := by
    exact_mod_cast hq

  have hX0 : 0 ≤ X := by
    linarith only [hqR, hX]

  have hE : 1 ≤ Real.exp (4*(17/50:ℝ)) :=
    Real.one_le_exp (by norm_num)

  have hmul :
      X ≤ X*Real.exp (4*(17/50:ℝ)) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hE hX0

  nlinarith only [hqR, hX, hmul]

/-- Strict ordered central evaluation implies strictly
positive total absolute orthant mass.

No rank restriction and no tail estimate are needed.
-/
theorem large_abs_mass_pos_of_eval
    {p : ℕ} {X : ℝ}
    (hX : 0 < X)
    (k : Fin p → ℕ)
    (heval : ∀ u : Fin p → ℝ,
      StrictMono u →
      (∀ i, u i ∈ Ioo 0 (17/50:ℝ)) →
      0 < (Matrix.of (fun i j : Fin p =>
        shiftedMoment (k j) (u i))).det) :
    0 < ∫ u,
      |shiftedOrthantIntegrand X
        (fun i _ => shiftedMoment (k i)) u|
        ∂positiveOrthant p := by
  classical

  let F := shiftedOrthantIntegrand X
    (fun i _ => shiftedMoment (k i))

  change 0 < ∫ u, |F u| ∂positiveOrthant p

  have hF : Integrable F (positiveOrthant p) :=
    integrable_shiftedOrthant hX k

  -- Existing strict integral positivity criterion.
  apply (integral_pos_iff_support_of_nonneg
    (fun u => abs_nonneg (F u)) hF.abs).2

  let B : ℝ := 17/50
  let d : ℝ := B / ((p:ℝ)+1)

  have hd : 0 < d := by
    dsimp [d,B]
    positivity

  let J (i : Fin p) :=
    Ioo ((i.val:ℝ)*d) (((i.val:ℝ)+1)*d)

  let T := univ.pi J

  have hJpos (i : Fin p) :
      J i ⊆ Ioi (0:ℝ) := by
    intro x hx
    exact
      (mul_nonneg
        (by positivity : 0 ≤ (i.val:ℝ))
        hd.le).trans_lt hx.1

  -- A product of positive-length intervals has
  -- strictly positive positive-orthant measure.
  have hTmass : 0 < positiveOrthant p T := by
    rw [positiveOrthant, Measure.pi_pi]
    apply pos_iff_ne_zero.2
    refine Finset.prod_ne_zero_iff.2
      (fun i _ => ?_)
    have hJi : MeasurableSet (J i) :=
      measurableSet_Ioo
    rw [Measure.restrict_apply hJi,
      inter_eq_left.mpr (hJpos i)]
    change volume
      (Ioo ((i.val:ℝ)*d) (((i.val:ℝ)+1)*d)) ≠ 0
    rw [Real.volume_Ioo, ← pos_iff_ne_zero,
      ENNReal.ofReal_pos]
    nlinarith only [hd]

  have hdp : ((p:ℝ)+1)*d = B := by
    dsimp [d]
    field_simp

  have hsub :
      T ⊆ Function.support (fun u => |F u|) := by
    intro u hu

    have hju (i : Fin p) : u i ∈ J i :=
      hu i (mem_univ i)

    have huB : ∀ i, u i ∈ Ioo 0 (17/50:ℝ) := by
      intro i
      refine ⟨hJpos i (hju i), ?_⟩

      have hi : (i.val:ℝ)+1 ≤ (p:ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt i.isLt

      have hi' : (i.val:ℝ)+1 ≤ (p:ℝ)+1 := by
        linarith only [hi]

      change u i < B

      exact (hju i).2.trans_le
        ((mul_le_mul_of_nonneg_right
          hi' hd.le).trans_eq hdp)

    have hmono : StrictMono u := by
      intro i j hij

      have hij' : (i.val:ℝ)+1 ≤ j.val := by
        exact_mod_cast Nat.succ_le_of_lt hij

      exact (hju i).2.trans
        ((mul_le_mul_of_nonneg_right
          hij' hd.le).trans_lt (hju j).1)

    have hpos : 0 < F u :=
      shiftedOrthantIntegrand_supplied_pos_of_eval
        (X := X) hmono (heval u hmono huB)

    exact (abs_pos.2 hpos.ne').ne'

  exact hTmass.trans_le (measure_mono hsub)

#print axioms large_tail_slope_1400
#print axioms large_abs_mass_pos_of_eval

end Nuttall.DeficitI
