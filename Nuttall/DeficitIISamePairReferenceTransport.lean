import Nuttall.DeficitIIReferenceAmplitudeReceipt
import Nuttall.DeficitIIPhysicalNormalizationLower
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- ONE actual reference amplitude produces
    all the missing reference receipts.

    No second amplitude center is required.

    The current pair and its physical
    stationary roots are supplied, not chosen. -/
theorem eventually_a53_same_pair_reference
    (t₀ M A B E Href : ℝ)

    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hB : 0 < B)
    (hE : 0 ≤ E)
    (hHref : 0 ≤ Href) :

    ∃ L > 0,

    let H₀ :=
      Href+20*L+
        (3/2)*Real.log 3+
        2*d24LogBudget B

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (ec er e : ℝ),

        let e₀ :=
          tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        er ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        ∀ {lam lamPrev : ℝ}

          (Sr : TempoA16Saddle er lam)
          (S : TempoA16Saddle e lam)
          (T : TempoA16Saddle e lamPrev)

          (fr fS fT : ℝ → ℝ)
          (zr zS zT : ℂ),

          |Sr.a| ≤ A*er^3 →
          |S.a| ≤ A*e^3 →
          |T.a| ≤ A*e^3 →

          |lamPrev-lam| ≤ 1/(q:ℝ) →

          A52StationaryData Sr fr zr B →
          A52StationaryData S fS zS B →
          A52StationaryData T fT zT B →

          -- D33 at the actual reference.
          |(d34Action B Sr fr zr).re+
            B*er*
              (Sr.a+(2/3)*B^2*er^3)| ≤
                E*er^5 →

          -- Actual D36 value, or any
          -- other verified bounded value.
          |tempoLogAmplitude
            (q:ℝ) er
            (d34Action B Sr fr zr)
            (Complex.log
              (d34Prefactor B Sr zr))| ≤
                Href →

          -- Reference margin for A49/A50.
          -(17/24)*B^2*er^3 ≤ Sr.a ∧

          -- Lower normalization for
          -- BOTH supplied A51 masses.
          -H₀ ≤ tempoLogAmplitude
            (q:ℝ) e
            (d34Action B S fS zS)
            (Complex.log
              (d34Prefactor B S zS)) ∧

          -H₀ ≤ tempoLogAmplitude
            (q:ℝ) e
            (d34Action B T fT zT)
            (Complex.log
              (d34Prefactor B T zT)) := by

  obtain ⟨L,hL,hTransport⟩ :=
    eventually_a52_same_pair_normalization
      t₀ M A B Href
      ht₀ hM hA hB

  let σ :=
    min (1/2:ℝ)
      (B^3/(96*(E+1)))

  have hσ : 0 < σ :=
    lt_min (by norm_num)
      (by positivity)

  refine ⟨L,hL,?_⟩

  intro H₀

  filter_upwards [

    hTransport,

    eventually_a47_physical_log_cost
      t₀ M A B Href
      ht₀ hM hA hB,

    eventually_tempo_tuning_parameter_guards
      t₀ M 128 1 (1/2)
      ht₀ hM (by norm_num)
      (by norm_num) (by norm_num),

    eventually_tempo_physicalEps_small
      t₀ hσ

    ] with q HLower HPref HWin HSmall

  intro hq ec er e e₀
    hcenter hrwin hwin
    lam lamPrev Sr S T
    fr fS fT zr zS zT
    har haS haT hPrev
    hDataR hDataS hDataT
    hAction hValue

  obtain ⟨her,_,_,_,_,_,hRatio,_⟩ :=
    HWin hq ec er hcenter hrwin

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have herUp : er ≤ 2*e₀ := by

    have H :=
      (div_le_iff₀ he₀).mp hRatio

    linarith only [H,he₀]

  have hSmall := HSmall hq

  have he₀Half : e₀ < 1/2 :=
    hSmall.trans_le (min_le_left _ _)

  have her1 : er ≤ 1 := by

    linarith only [herUp,he₀Half]

  -- Absorb the actual D33 fifth-order
  -- error at the reference point.

  have hErr : E*er ≤ B^3/48 := by

    have H :=
      (lt_div_iff₀
        (show 0 < 96*(E+1)
          by positivity)).mp
        (hSmall.trans_le
          (min_le_right _ _))

    have H' :=
      mul_le_mul_of_nonneg_left
        herUp hE

    nlinarith only [H,H',he₀.le]

  -- D26/A47a at the SAME reference root.

  have hCost :
      |a47LogCost (q:ℝ) er
        (d34Prefactor B Sr zr)|+Href ≤
          (B^3/48)*(q:ℝ)*er^4 :=

    (HPref hq ec er hcenter hrwin
      her1 Sr zr har hDataR.size).2.2

  -- A53a: both missing reference receipts.

  obtain ⟨hMargin,hRefLower⟩ :=
    a53_reference_margin_of_value
      Sr fr zr
      hqR her hB hHref
      hErr hAction hCost hValue

  -- A52: transport to the actual A44 pair.

  have hBoth :=
    HLower hq ec er e
      hcenter hrwin hwin
      Sr S T
      fr fS fT zr zS zT
      har haS haT hPrev
      hDataR hDataS hDataT
      hRefLower

  exact ⟨hMargin,hBoth⟩

end
end Nuttall.DeficitII


