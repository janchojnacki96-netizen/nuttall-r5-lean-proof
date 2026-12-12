import Nuttall.DeficitIAiryLowerReflection
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

open scoped Matrix.Norms.Operator

noncomputable section

/-- Fixed positive lower bound for the
exponential damping parameter. -/
theorem d7_absorb_fixed
    (x a a₀ : ℝ)
    (hx : 0 ≤ x)
    (ha₀ : 0 < a₀)
    (ha : a₀ ≤ a) :
    x * Real.exp (-(a*x)) ≤
      Real.exp (-1) / a₀ := by

  calc
    _ ≤ x * Real.exp (-(a₀*x)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr
          (neg_le_neg
            (mul_le_mul_of_nonneg_right ha hx)))
        hx

    _ ≤ _ := by

      apply (le_div_iff₀ ha₀).2

      calc
        _ = (a₀*x)*Real.exp (-(a₀*x)) := by
          ring

        _ ≤ _ :=
          Real.mul_exp_neg_le_exp_neg_one _

/-- A logarithmic exponent budget is sufficient
even when the damping parameter tends to zero. -/
theorem d7_absorb_of_log_budget
    (q ρ a : ℝ)
    (hq : 0 < q)
    (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1)

    (hbudget :
      Real.log q ≤ q*a*ρ^(3/2 : ℝ)) :

    q*ρ^(3/2 : ℝ) *
      Real.exp (-(q*a*ρ^(3/2 : ℝ))) ≤ 1 := by

  have he :
      Real.exp (-(q*a*ρ^(3/2 : ℝ))) ≤
        1/q := by

    calc
      _ ≤ Real.exp (-Real.log q) :=
        Real.exp_le_exp.mpr (neg_le_neg hbudget)

      _ = _ := by
        rw [Real.exp_neg, Real.exp_log hq,
          one_div]

  calc
    _ ≤ (q*ρ^(3/2 : ℝ))*(1/q) :=
      mul_le_mul_of_nonneg_left he
        (by positivity)

    _ = ρ^(3/2 : ℝ) := by
      field_simp [hq.ne'] <;> ring

    _ ≤ 1 :=
      Real.rpow_le_one hρ.le hρ₁
        (by norm_num)

/-- Explicit epsilon lower bound from the
defining Lambert equation in manuscript §4.

No asymptotic expansion of Lambert W is used. -/
theorem d7_epsilon_lower_of_lambert
    (q X W ε : ℝ)
    (hq : 0 < q)
    (hL : 1 ≤ Real.log q)
    (hX : Real.pi ≤ X)
    (hW : 0 < W)

    (hLambert :
      W*Real.exp W =
        Real.exp (5/4 : ℝ)*q/(4*X))

    (hε : ε = 1/W) :

    1/Real.log q ≤ ε := by

  have hXpos : 0 < X :=
    Real.pi_pos.trans_le hX

  have he : Real.exp (5/4 : ℝ) ≤ 4*X := by

    have H :=
      Real.exp_lt_two_add_div_two_sub
        (by norm_num : 0 < (5/4 : ℝ))
        (by norm_num : (5/4 : ℝ) < 2)

    norm_num at H

    linarith [Real.two_le_pi]

  have hWe : W*Real.exp W ≤ q := by

    rw [hLambert]

    apply (div_le_iff₀
      (by positivity : 0 < 4*X)).2

    calc
      _ ≤ (4*X)*q :=
        mul_le_mul_of_nonneg_right he hq.le

      _ = _ := by ring

  have hWL : W ≤ Real.log q := by

    by_contra! h

    have hW₁ : 1 ≤ W :=
      hL.trans h.le

    have hexp : q < Real.exp W := by

      calc
        q = Real.exp (Real.log q) :=
          (Real.exp_log hq).symm

        _ < _ := Real.exp_lt_exp.mpr h

    have hexp' :
        Real.exp W ≤ W*Real.exp W := by

      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right
          hW₁ (Real.exp_pos W).le

    exact (not_lt_of_ge hWe)
      (hexp.trans_le hexp')

  rw [hε]

  exact one_div_le_one_div_of_le hW hWL

/-- Both manuscript radii belong to a common
range, without identifying them with each other. -/
theorem d7_manuscript_radius_bounds
    (L ρ : ℝ)
    (hL : 1 ≤ L)
    (hρ :
      ρ = 1/L^2 ∨ ρ = 1/L^3) :
    1/L^3 ≤ ρ ∧ ρ ≤ 1 := by

  have hLp : 0 < L := by linarith

  have h23 : L^2 ≤ L^3 := by

    calc
      _ = L^2*1 := by ring

      _ ≤ L^2*L :=
        mul_le_mul_of_nonneg_left
          hL (sq_nonneg L)

      _ = _ := by ring

  have h2 : (1 : ℝ) ≤ L^2 := by

    simpa using
      pow_le_pow_left₀
        (by norm_num : 0 ≤ (1 : ℝ)) hL 2

  have h3 : (1 : ℝ) ≤ L^3 :=
    h2.trans h23

  rcases hρ with rfl | rfl

  · constructor

    · exact one_div_le_one_div_of_le
        (by positivity) h23

    · apply (div_le_iff₀
        (by positivity : 0 < L^2)).2

      simpa using h2

  · refine ⟨le_rfl, ?_⟩

    apply (div_le_iff₀
      (by positivity : 0 < L^3)).2

    simpa using h3

/-- Quantitative logarithmic budgets for the
two manuscript regimes.

The exponent is allowed to decrease as b/log q.
A is the auxiliary matching constant. -/
theorem d7_manuscript_budgets
    (q ρ a b A : ℝ)

    (hq : 0 < q)
    (hL : 1 ≤ Real.log q)
    (hb : 0 < b)

    (hρlo : 1/(Real.log q)^3 ≤ ρ)
    (ha : b/Real.log q ≤ a)

    (hthreshold :
      40320 ≤ b*Real.log q)

    (hsmall :
      40320*A ≤ (Real.log q)^2) :

    Real.log q ≤ q*a*ρ^(3/2 : ℝ) ∧
      A ≤ q*ρ^2 := by

  let L : ℝ := Real.log q

  have hLp : 0 < L := by
    change 0 < Real.log q
    linarith

  have hL₁ : 1 ≤ L := hL

  change 1/L^3 ≤ ρ at hρlo
  change b/L ≤ a at ha
  change 40320 ≤ b*L at hthreshold
  change 40320*A ≤ L^2 at hsmall

  have hρ : 0 < ρ :=
    (show 0 < 1/L^3 by positivity).trans_le hρlo

  have ha₀ : 0 ≤ a :=
    (show 0 ≤ b/L by positivity).trans ha

  -- Explicit Taylor lower bound: exp L ≥ L^8/8!.
  have hTaylor : L^8/40320 ≤ q := by

    have H :=
      Real.pow_div_factorial_le_exp L hLp.le 8

    norm_num [Nat.factorial] at H

    simpa only [L, Real.exp_log hq] using H

  have hinv (n : ℕ) :
      1/L^n = L^(-(n : ℝ)) := by

    rw [Real.rpow_neg hLp.le,
      Real.rpow_natCast, one_div]

  -- A common lower estimate for ρ^(3/2).
  have hρp :
      1/L^5 ≤ ρ^(3/2 : ℝ) := by

    calc
      _ = L^(-5 : ℝ) := by
        simpa using hinv 5

      _ ≤ L^(-(9/2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le
          hL₁ (by norm_num)

      _ = (1/L^3)^(3/2 : ℝ) := by

        rw [hinv 3, ← Real.rpow_mul hLp.le]

        congr 1 <;> norm_num

      _ ≤ _ :=
        Real.rpow_le_rpow
          (by positivity) hρlo (by norm_num)

  -- First budget: b*q ≥ L^7.
  have h7 : L^7 ≤ b*q := by

    have H : L^7*40320 ≤ b*L^8 := by

      calc
        _ ≤ L^7*(b*L) :=
          mul_le_mul_of_nonneg_left
            hthreshold (by positivity)

        _ = _ := by ring

    calc
      _ ≤ b*(L^8/40320) := by

        rw [← mul_div_assoc]

        exact (le_div_iff₀
          (by norm_num :
            (0 : ℝ) < 40320)).2 H

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          hTaylor hb.le

  -- Second budget: q ≥ A*L^6.
  have h6 : A*L^6 ≤ q := by

    have H : (A*L^6)*40320 ≤ L^8 := by

      calc
        _ = L^6*(40320*A) := by ring

        _ ≤ L^6*L^2 :=
          mul_le_mul_of_nonneg_left
            hsmall (by positivity)

        _ = _ := by ring

    exact ((le_div_iff₀
      (by norm_num : (0 : ℝ) < 40320)).2 H).trans hTaylor

  constructor

  · change L ≤ q*a*ρ^(3/2 : ℝ)

    calc
      L ≤ b*q/L^6 := by

        apply (le_div_iff₀
          (by positivity : 0 < L^6)).2

        calc
          _ = L^7 := by ring
          _ ≤ _ := h7

      _ = q*(b/L)*(1/L^5) := by
        field_simp [hLp.ne'] <;> ring

      _ ≤ q*a*ρ^(3/2 : ℝ) :=

        mul_le_mul
          (mul_le_mul_of_nonneg_left ha hq.le)
          hρp
          (by positivity)
          (mul_nonneg hq.le ha₀)

  · have hρsq :
        (1/L^3)^2 ≤ ρ^2 :=
      pow_le_pow_left₀
        (by positivity) hρlo 2

    calc
      A ≤ q/L^6 :=
        (le_div_iff₀
          (by positivity : 0 < L^6)).2 h6

      _ = q*(1/L^3)^2 := by
        field_simp [hLp.ne'] <;> ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          hρsq hq.le

/-- Absorption in both manuscript regimes.
Returns both the exponential estimate and
the smallness of the auxiliary matching error. -/
theorem d7_manuscript_absorption
    (q ρ a b A : ℝ)
    (hq : 0 < q)
    (hL : 1 ≤ Real.log q)
    (hb : 0 < b)

    (hradius :
      ρ = 1/(Real.log q)^2 ∨
      ρ = 1/(Real.log q)^3)

    (ha : b/Real.log q ≤ a)

    (hthreshold :
      40320 ≤ b*Real.log q)

    (hsmall :
      40320*A ≤ (Real.log q)^2) :

    (q*ρ^(3/2 : ℝ) *
      Real.exp (-(q*a*ρ^(3/2 : ℝ))) ≤ 1) ∧

    A/(q*ρ^2) ≤ 1 := by

  obtain ⟨hlo, hhi⟩ :=
    d7_manuscript_radius_bounds
      (Real.log q) ρ hL hradius

  have hρ : 0 < ρ :=
    (show 0 < 1/(Real.log q)^3 by
      positivity).trans_le hlo

  obtain ⟨hphase, haux⟩ :=
    d7_manuscript_budgets
      q ρ a b A hq hL hb
      hlo ha hthreshold hsmall

  constructor

  · exact d7_absorb_of_log_budget
      q ρ a hq hρ hhi hphase

  · apply (div_le_iff₀
      (by positivity : 0 < q*ρ^2)).2

    simpa only [one_mul] using haux

/-- Pure arithmetic absorption of the already
proved shifted matching bound.

No Airy or reflection estimate is repeated. -/
theorem d7_absorb_matching_rhs
    (q ρ a K M A : ℝ)

    (hq : 0 < q)
    (hρ : 0 < ρ)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)

    (hsmall : A/(q*ρ^2) ≤ 1)

    (habs :
      q*ρ^(3/2 : ℝ) *
        Real.exp (-(q*a*ρ^(3/2 : ℝ))) ≤ 1) :

    A/(q*ρ^2) +

      (1+A/(q*ρ^2)) *
        (K^2*M/Real.sqrt ρ) *
          Real.exp (-(q*a*ρ^(3/2 : ℝ))) ≤

    (A+2*K^2*M)/(q*ρ^2) := by

  let δ : ℝ := A/(q*ρ^2)
  let e : ℝ :=
    Real.exp (-(q*a*ρ^(3/2 : ℝ)))

  have hδ₀ : 0 ≤ δ := by
    unfold δ
    positivity

  have hδ₁ : δ ≤ 1 := hsmall

  have hp : 0 < ρ^(3/2 : ℝ) :=
    Real.rpow_pos_of_pos hρ _

  have hs : 0 < Real.sqrt ρ :=
    Real.sqrt_pos.mpr hρ

  have he : e ≤ 1/(q*ρ^(3/2 : ℝ)) := by

    apply (le_div_iff₀
      (by positivity :
        0 < q*ρ^(3/2 : ℝ))).2

    simpa only [e, mul_comm] using habs

  have hscale :
      Real.sqrt ρ * ρ^(3/2 : ℝ) =
        ρ^2 := by

    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_add hρ]

    norm_num

  have hcor :
      (K^2*M/Real.sqrt ρ)*e ≤
        K^2*M/(q*ρ^2) := by

    calc
      _ ≤ (K^2*M/Real.sqrt ρ) *
          (1/(q*ρ^(3/2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          he (by positivity)

      _ = _ := by

        rw [← hscale]

        field_simp [hq.ne', hp.ne', hs.ne']
          <;> ring

  change δ+(1+δ)*(K^2*M/Real.sqrt ρ)*e
    ≤ _

  calc
    _ = δ+(1+δ)*
          ((K^2*M/Real.sqrt ρ)*e) := by ring

    _ ≤ δ+2*(K^2*M/(q*ρ^2)) := by

      apply add_le_add le_rfl

      exact mul_le_mul
        (by linarith : 1+δ ≤ 2)
        hcor
        (by positivity)
        (by positivity)

    _ = _ := by
      unfold δ
      ring

/-- Both endpoints, with the same absorbed
constant. Outside the wedge no phase estimate
is required.

Reflection and upper matching are reused. -/
theorem d7_uniform_matching_both
    (Nu Nl : Matˣ)
    (Pu Pl : Mat)
    (inside : Bool)
    (f φ : ℂ)
    (q κ ε ρ K M A : ℝ)

    (hq : 0 < q)
    (hρ : 0 < ρ)
    (hK : 0 ≤ K)
    (hA : 0 ≤ A)

    (haux :
      ‖Pu*(↑Nu⁻¹ : Mat)-1‖ ≤
        A/(q*ρ^2))

    (hNu :
      ‖(Nu : Mat)‖ ≤ K/ρ^(1/4 : ℝ))

    (hNui :
      ‖(↑Nu⁻¹ : Mat)‖ ≤ K/ρ^(1/4 : ℝ))

    (hM : ‖f‖ ≤ M)

    (hphase : inside = true →
      φ.re ≤ -(κ*ε*ρ^(3/2 : ℝ)))

    (hsmall : A/(q*ρ^2) ≤ 1)

    (habs :
      q*ρ^(3/2 : ℝ) *
        Real.exp
          (-(q*κ*ε*ρ^(3/2 : ℝ))) ≤ 1)

    (hNl :
      (Nl : Mat) =
        d7Reflection false (Nu : Mat))

    (hPl :
      Pl =
        d7Reflection false
          (d7ShiftExit inside Pu
            (d7ExitCoefficient f φ q))) :

    (‖d7ShiftExit inside Pu
        (d7ExitCoefficient f φ q) *
          (↑Nu⁻¹ : Mat)-1‖ ≤
      (A+2*K^2*M)/(q*ρ^2)) ∧

    (‖Pl*(↑Nl⁻¹ : Mat)-1‖ ≤
      (A+2*K^2*M)/(q*ρ^2)) := by

  have hM₀ : 0 ≤ M :=
    (norm_nonneg f).trans hM

  have hU :
      ‖d7ShiftExit inside Pu
        (d7ExitCoefficient f φ q) *
          (↑Nu⁻¹ : Mat)-1‖ ≤
      (A+2*K^2*M)/(q*ρ^2) := by

    cases inside

    · simp only [d7ShiftExit,
        Bool.false_eq_true, if_false]

      exact haux.trans
        (div_le_div_of_nonneg_right
          (le_add_of_nonneg_right
            (by positivity))
          (by positivity))

    · have H :=
        d7_exit_shift_circle_bound
          Nu Pu f φ
          q κ ε ρ K M (A/(q*ρ^2))
          hq hρ hK
          haux hNu hNui hM
          (hphase rfl)

      refine H.trans ?_

      simpa only [mul_assoc] using
        d7_absorb_matching_rhs
          q ρ (κ*ε) K M A
          hq hρ hM₀ hA hsmall
          (by simpa only [mul_assoc] using habs)

  refine ⟨hU, ?_⟩

  exact d7_lower_matching_bound false
    Nu Nl
    (d7ShiftExit inside Pu
      (d7ExitCoefficient f φ q))
    Pl
    ((A+2*K^2*M)/(q*ρ^2))
    hNl hPl hU

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7_absorb_fixed
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_epsilon_lower_of_lambert
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_manuscript_budgets
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_manuscript_absorption
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_absorb_matching_rhs
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_uniform_matching_both

