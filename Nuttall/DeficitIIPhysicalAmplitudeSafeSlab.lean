import Nuttall.DeficitIIPhysicalLogAmplitudeBudget
import Nuttall.DeficitIISaddlePhysicalComposition
import Nuttall.DeficitIICorrectionGraphHandoff
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI

noncomputable section

set_option autoImplicit false

/-- One-sided geometric condition sufficient
    for positive correction room in C.

    Bounded amplitude at rank p implies
    membership with a strict cubic margin.

    The predecessor is handled by the actual
    A16 ordering of the signed endpoints. -/
theorem a47_same_pair_safe_slab
    {q e lamS lamT B E Hmax : ℝ}

    (S : TempoA16Saddle e lamS)
    (T : TempoA16Saddle e lamT)
    (fS fT : ℝ → ℝ)
    (zS zT : ℂ)

    (hq : 0 < q)
    (he : 0 < e)
    (hB : 0 < B)
    (hHmax : 0 ≤ Hmax)

    (hOrder : S.a ≤ T.a)

    (hSmall : E*e ≤ B^3/48) :

    let wS := c18W S.a S.b zS
    let wT := c18W T.a T.b zT

    let AS :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lamS e fS wS -
          ((B*e:ℝ):ℂ)*wS

    let AT :=
      c18LiteralPhi
        T.a T.b T.u T.h T.R lamT e fT wT -
          ((B*e:ℝ):ℂ)*wT

    let PS := d17P B
      (c18Params S.a S.b S.u S.h S.R e,zS)

    let PT := d17P B
      (c18Params T.a T.b T.u T.h T.R e,zT)

    let HS := tempoLogAmplitude
      q e AS (Complex.log PS)

    let HT := tempoLogAmplitude
      q e AT (Complex.log PT)

    -- Actual D33/D20 receipts.

    |AS.re+B*e*(S.a+(2/3)*B^2*e^3)| ≤
      E*e^5 →

    |AT.re+B*e*(T.a+(2/3)*B^2*e^3)| ≤
      E*e^5 →

    -- A47a: same prefactors, same points.

    |a47LogCost q e PS|+Hmax ≤
      (B^3/48)*q*e^4 →

    |a47LogCost q e PT|+Hmax ≤
      (B^3/48)*q*e^4 →

    -- Bounded amplitude implies membership.
    -- No amplitude zero is assumed.

    (HS ≤ Hmax →
      -(17/24)*B^2*e^3 ≤ S.a) ∧

    -- The explicit safe slab for BOTH ranks.

    (-(3/4)*B^2*e^3 ≤ S.a →

      AS.re ≤ (5/48)*B^3*e^4 ∧
      AT.re ≤ (5/48)*B^3*e^4 ∧

      HS ≤ (B^3/8)*q*e^4 ∧
      HT ≤ (B^3/8)*q*e^4) := by

  intro wS wT AS AT PS PT HS HT
    hActS hActT hCostS hCostT

  have hErr :
      E*e^5 ≤ (B^3/48)*e^4 := by

    calc
      E*e^5 = (E*e)*e^4 := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          hSmall (pow_nonneg he.le 4)

  have hBalanceS :
      HS = q*AS.re+a47LogCost q e PS := by

    unfold HS tempoLogAmplitude a47LogCost
    ring

  have hBalanceT :
      HT = q*AT.re+a47LogCost q e PT := by

    unfold HT tempoLogAmplitude a47LogCost
    ring

  constructor

  · -- Every bounded-amplitude point of p
    -- lies strictly inside the safe slab.

    intro hAmp

    have hScaled :
        q*AS.re ≤ (B^3/48)*q*e^4 := by

      linarith only [
        hBalanceS,hAmp,hCostS,
        neg_le_abs (a47LogCost q e PS)]

    have hAction :
        AS.re ≤ (B^3/48)*e^4 := by

      by_contra! hbad
      have H := mul_lt_mul_of_pos_left hbad hq
      nlinarith only [hScaled, H]

    by_contra! hbad
    have H := mul_lt_mul_of_pos_left hbad (mul_pos hB he)
    nlinarith only [(abs_le.mp hActS).1, hAction, hErr, H]

  · intro hSafeS

    have hSafeT :
        -(3/4)*B^2*e^3 ≤ T.a :=
      hSafeS.trans hOrder

    -- D20 controls the action
    -- throughout the explicit slab.

    have hOne {a : ℝ} {F : ℂ}
        (ha : -(3/4)*B^2*e^3 ≤ a)
        (hAct :
          |F.re+B*e*(a+(2/3)*B^2*e^3)| ≤
            E*e^5) :
        F.re ≤ (5/48)*B^3*e^4 := by

      have H :=
        mul_le_mul_of_nonneg_left
          ha (mul_nonneg hB.le he.le)

      nlinarith only [
        H,(abs_le.mp hAct).2,hErr]

    have hAS := hOne hSafeS hActS
    have hAT := hOne hSafeT hActT

    have hHS :
        HS ≤ (B^3/8)*q*e^4 := by

      have H :=
        mul_le_mul_of_nonneg_left
          hAS hq.le

      nlinarith only [
        H,hBalanceS,hCostS,hHmax,
        le_abs_self (a47LogCost q e PS)]

    have hHT :
        HT ≤ (B^3/8)*q*e^4 := by

      have H :=
        mul_le_mul_of_nonneg_left
          hAT hq.le

      nlinarith only [
        H,hBalanceT,hCostT,hHmax,
        le_abs_self (a47LogCost q e PT)]

    exact ⟨hAS,hAT,hHS,hHT⟩

end
end Nuttall.DeficitII
