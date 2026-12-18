import Nuttall.DeficitIICentralPhysicalIVT
import Nuttall.DeficitIIPhysicalActionStability
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- The actual D36 center has ZERO literal
    log amplitude for every supplied physical
    D33 witness at that same rank.

    No second IVT and no second saddle choice.

    Also preserve the reference band and
    the existing fifth-order action error. -/
theorem eventually_a55_reference_zero_receipt
    (t₀ B : ℝ)
    (hB : 0 < B)
    (α : ℂ)
    (hα : α^2 = I) :

    ∃ E ≥ 0,

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (lam : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |lam-(1+e₀*tempoA16CentralU e₀)| ≤
          10/(q:ℝ) →

        let l := d18Left B e₀

        ∀ χ : ℝ → ℝ → ℝ,

          ∃ er ∈ Icc l e₀,

            |er-e₀| ≤ 2*B^2*e₀^3 ∧

            ∀ (Sr : TempoA16Saddle er lam)
              (fr : ℝ → ℝ)
              (zr : ℂ),

              A52StationaryData
                Sr fr zr B →

              |Sr.a| ≤
                tempoA16Band (2*B^2)*er^3 ∧

              |(d34Action B Sr fr zr).re+
                B*er*
                  (Sr.a+(2/3)*B^2*er^3)| ≤
                    E*er^5 ∧

              tempoLogAmplitude
                (q:ℝ) er
                (d34Action B Sr fr zr)
                (Complex.log
                  (d34Prefactor B Sr zr)) = 0 := by

  obtain ⟨X,_,_,E,hE,H⟩ :=
    d36_uniform_physical_ivt_with_receipt
      t₀ B hB α hα

  refine ⟨E,hE,?_⟩

  filter_upwards [H] with q HQ

  intro hq lam e₀ hnear l χ

  obtain ⟨A,P,_,_,hReg,
    er,her,hZero,hDist,hReceipt⟩ :=
    HQ hq lam hnear χ

  have herClosed : er ∈ Icc l e₀ :=
    Ioo_subset_Icc_self her

  refine ⟨er,herClosed,hDist,?_⟩

  intro Sr fr zr hData

  -- Original D36 choice, identified
  -- with the SUPPLIED A52/D33 root.

  have R :=
    hReceipt Sr zr
      hData.size hData.equation

  have hRegR :=
    hReg er herClosed

  -- Exact complex action identity.
  -- No loss of period or normalization.

  have hAe :
      A er = d34Action B Sr fr zr := by

    unfold d34Action

    dsimp only

    rw [hData.literal]

    rw [hRegR.1,R.joint,
      c18_joint_w_literal]

  -- Exact regular prefactor identity.

  have hPe :
      P er = d34Prefactor B Sr zr := by

    simpa only [R.joint,d34Prefactor]
      using hRegR.2.1

  have hError :
      |(d34Action B Sr fr zr).re+
        B*er*
          (Sr.a+(2/3)*B^2*er^3)| ≤
            E*er^5 := by

    simpa only [hAe] using R.error

  -- The ORIGINAL D18 zero.

  have hLiteralZero :
      tempoLogAmplitude
        (q:ℝ) er
        (d34Action B Sr fr zr)
        (Complex.log
          (d34Prefactor B Sr zr)) = 0 := by

    simpa only [d18Amplitude,hAe,hPe]
      using hZero

  exact ⟨R.band,hError,hLiteralZero⟩

end
end Nuttall.DeficitII
