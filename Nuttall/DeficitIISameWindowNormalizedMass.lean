import Nuttall.DeficitIISamePairReferenceTransport
import Nuttall.DeficitIISameWindowCentralDecay
import Nuttall.DeficitIISamePairCentralMass
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- D18/D36 value on the actual supplied
    reference saddle. -/
theorem a54_literal_zero_of_d18
    {q er lam B : ℝ}
    (Sr : TempoA16Saddle er lam)
    (fr : ℝ → ℝ)
    (zr : ℂ)
    (A P : ℝ → ℂ)

    (hAction :
      (A er).re =
        (d34Action B Sr fr zr).re)

    (hPref :
      ‖P er‖ =
        ‖d34Prefactor B Sr zr‖)

    (hZero :
      d18Amplitude q A P er = 0) :

    tempoLogAmplitude
      q er
      (d34Action B Sr fr zr)
      (Complex.log
        (d34Prefactor B Sr zr)) = 0 := by

  have hValue :
      |d18Amplitude q A P er| ≤ 0 := by
    rw [hZero,abs_zero]

  have H :=
    a53_reference_value_of_d18
      Sr fr zr A P
      hAction hPref hValue

  obtain ⟨hlo,hhi⟩ := abs_le.mp H

  linarith only [hlo,hhi]

/-- C44's normalization, written using
    the actual Cartesian saddle coordinates. -/
def a54CentralNormalizer
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (f : ℝ → ℝ)
    (w : ℂ) : ℝ :=

  Real.exp ((q:ℝ)*
    (c13Action e
      (c18LiteralPhi
        S.a S.b S.u S.h S.R lam e f)
      (cartPoint w.re w.im)).re)

/-- Exact agreement with A51.
    There is no normalization factor. -/
theorem a54_c44_normalizer_eq
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (f : ℝ → ℝ)
    (w : ℂ) :

    a54CentralNormalizer S q f w =

      Real.exp
        ((q:ℝ)*
          (a51CentralAction S f w).re) := by

  have hw : cartPoint w.re w.im = w := by
    apply Complex.ext <;>
      simp only [cartPoint_re,cartPoint_im]

  unfold a54CentralNormalizer
    a51CentralAction

  rw [hw]

/-- Consume A51.normalized directly.

    D34 and A51 use the same action
    and the same regular prefactor. -/
theorem a54_normalized_from_lower
    {e lam c D J Cp H₀ : ℝ}

    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (f : ℝ → ℝ)
    (z : ℂ)

    (H :
      A51CentralMassData S q f
        (c18W S.a S.b z)
        (a51PhysicalPrefactor S z)
        c D J Cp)

    (hLower :
      -H₀ ≤ tempoLogAmplitude
        (q:ℝ) e
        (d34Action (2*Real.log 2) S f z)
        (Complex.log
          (d34Prefactor
            (2*Real.log 2) S z))) :

    a51CentralMass S q f
      (c18W S.a S.b z) /

      a54CentralNormalizer S q f
        (c18W S.a S.b z) ≤

      (a51CentralConstant D J *
        Real.exp (H₀+Cp)) *

      Real.exp
        (-(c*Real.log 2)/
          c13Scale (q:ℝ)) := by

  rw [a54_c44_normalizer_eq]

  exact H.normalized H₀ hLower

/-- One actual reference zero supplies
    the two normalized central masses.

    The pair, cuts and all three D33
    stationary roots are supplied.

    A53 -> A50 (including A49)
        -> A51.normalized.

    No second scalar saddle is selected. -/
theorem eventually_a54_same_window_normalized_mass
    (t₀ M A E m : ℝ)
    (J : NNReal)

    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hE : 0 ≤ E)
    (hm : 0 < m)

    (hMcenter :
      2*(2*Real.log 2)^2 ≤ M) :

    let B := 2*Real.log 2
    let c := B^2/2
    let D := 3*B^2
    let k := c*Real.log 2

    ∃ H₀ : ℝ,

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q)
        (p : ℕ)
        (er e : ℝ),

        let e₀ :=
          tempoPhysicalEps q hq t₀

        2 ≤ p →

        er ∈ Icc (d18Left B e₀) e₀ →

        e ∈ Icc
          (er-10/(q:ℝ))
          (er+10/(q:ℝ)) →

        1 ≤ (q:ℝ)*e^3 →

        ∀ {δA X d U : ℝ}

          (Sr : TempoA16Saddle er
            ((p:ℝ)/(q:ℝ)))

          (S : TempoA16Saddle e
            ((p:ℝ)/(q:ℝ)))

          (T : TempoA16Saddle e
            (((p-1:ℕ):ℝ)/(q:ℝ)))

          (fr fS fT : ℝ → ℝ)
          (zr zS zT : ℂ),

          |Sr.a| ≤ A*er^3 →
          |S.a| ≤ A*e^3 →
          |T.a| ≤ A*e^3 →

          S.a ≤ T.a →

          A44PhysicalCutData
            S fS δA m X (J:ℝ) d U →

          A44PhysicalCutData
            T fT δA m X (J:ℝ) d U →

          A52StationaryData Sr fr zr B →
          A52StationaryData S fS zS B →
          A52StationaryData T fT zT B →

          -- Actual D33 reference error.
          |(d34Action B Sr fr zr).re+
            B*er*
              (Sr.a+(2/3)*B^2*er^3)| ≤
                E*er^5 →

          -- The exact remaining D36 value.
          tempoLogAmplitude
            (q:ℝ) er
            (d34Action B Sr fr zr)
            (Complex.log
              (d34Prefactor B Sr zr)) = 0 →

          let wS := c18W S.a S.b zS
          let wT := c18W T.a T.b zT

          C28SaddleRoom S wS.re c D ∧
          C28SaddleRoom T wT.re c D ∧

          A51CentralMassData
            S q fS wS
            (a51PhysicalPrefactor S zS)
            c D (J:ℝ) (d24LogBudget B) ∧

          A51CentralMassData
            T q fT wT
            (a51PhysicalPrefactor T zT)
            c D (J:ℝ) (d24LogBudget B) ∧

          a51CentralMass S q fS wS /
            a54CentralNormalizer S q fS wS ≤

            (a51CentralConstant D (J:ℝ) *
              Real.exp
                (H₀+d24LogBudget B)) *
              Real.exp
                (-k/c13Scale (q:ℝ)) ∧

          a51CentralMass T q fT wT /
            a54CentralNormalizer T q fT wT ≤

            (a51CentralConstant D (J:ℝ) *
              Real.exp
                (H₀+d24LogBudget B)) *
              Real.exp
                (-k/c13Scale (q:ℝ)) := by

  intro B c D k

  have hB : 0 < B := by
    unfold B
    exact mul_pos (by norm_num)
      (Real.log_pos (by norm_num))

  have hJ : 0 ≤ (J:ℝ) :=
    NNReal.coe_nonneg J

  -- A53 with reference budget EXACTLY zero.

  obtain ⟨L,hL,HReference⟩ :=
    eventually_a53_same_pair_reference
      t₀ M A B E 0
      ht₀ hM hA hB hE (by norm_num)

  let H₀ :=
    (0:ℝ)+20*L+
      (3/2)*Real.log 3+
      2*d24LogBudget B

  refine ⟨H₀,?_⟩

  have HDecay :=
    (eventually_a50_same_window_central_decay
      t₀ M A B (J:ℝ) m
      ht₀ hM hA hB hJ hm).2

  filter_upwards [

    HReference,

    HDecay,

    eventually_a51_same_pair_central_mass
      t₀ M A m J ht₀ hM hA hm

    ] with q HRef HD HM

  intro hq p er e e₀ hp
    hCenter hwin hscale3
    δA X d U
    Sr S T fr fS fT zr zS zT
    har haS haT hOrder
    hCutS hCutT
    hDataR hDataS hDataT
    hAction hZero wS wT

  -- D18 reference is the center
  -- of the narrow physical window.

  have hcenter :
      |er-e₀| ≤ M*e₀^3 :=
    a53_d18_center_budget
      (tempo_physicalEps_pos q hq t₀).le
      hMcenter hCenter

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have h10 : 0 ≤ 10/(q:ℝ) := by
    positivity

  have hrwin :
      er ∈ Icc
        (er-10/(q:ℝ))
        (er+10/(q:ℝ)) :=
    ⟨by linarith only [h10],
     by linarith only [h10]⟩

  -- The ACTUAL adjacent ranks,
  -- with subtraction in Nat first.

  have hcast :
      ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by
    rw [Nat.cast_sub
      (show 1 ≤ p by omega),
      Nat.cast_one]

  have hPrev :
      |((p-1:ℕ):ℝ)/(q:ℝ)-
        (p:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ) := by

    rw [hcast,← sub_div]

    rw [show
      (p:ℝ)-1-(p:ℝ) = -1 by ring]

    rw [neg_div,abs_neg,
      abs_of_nonneg
        (show 0 ≤ 1/(q:ℝ) by positivity)]

  have hValue :
      |tempoLogAmplitude
        (q:ℝ) er
        (d34Action B Sr fr zr)
        (Complex.log
          (d34Prefactor B Sr zr))| ≤ 0 := by
    rw [hZero,abs_zero]

  -- A53: BOTH reference receipts
  -- from the SAME D36 value.

  obtain ⟨hMargin,hLowerS,hLowerT⟩ :=
    HRef hq er er e
      hcenter hrwin hwin
      Sr S T fr fS fT zr zS zT
      har haS haT hPrev
      hDataR hDataS hDataT
      hAction hValue

  -- A50 includes A49.
  -- No repeated saddle or room producer.

  obtain ⟨_,hRoomS,_,hRoomT,
    hDecayS,hDecayT⟩ :=
    HD hq er er e
      hcenter hrwin hwin
      Sr S T fS fT zS zT
      har haS haT hOrder hMargin
      hCutS hCutT
      hDataS.size hDataS.equation
      hDataT.size hDataT.equation

  -- A51: SAME cuts and SAME actual roots.

  obtain ⟨hMassS,hMassT⟩ :=
    HM hq er e
      hcenter hwin hscale3
      S T fS fT zS zT
      haS haT hCutS hCutT
      hDataS.size hDataT.size
      hRoomS hRoomT hDecayS hDecayT

  -- Final normalization.
  -- No new integration or contour estimate.

  exact ⟨hRoomS,hRoomT,hMassS,hMassT,

    a54_normalized_from_lower
      S q fS zS hMassS hLowerS,

    a54_normalized_from_lower
      T q fT zT hMassT hLowerT⟩

end
end Nuttall.DeficitII
