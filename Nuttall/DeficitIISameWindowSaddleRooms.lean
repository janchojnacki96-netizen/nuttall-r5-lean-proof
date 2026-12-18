import Nuttall.DeficitIISameStationaryShift
import Nuttall.DeficitIISignedWindowSafeSlab
import Nuttall.DeficitIICorrectionGraphHandoff
import Nuttall.DeficitIITuningParameterGuards
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Both actual A44 cuts receive positive
    correction room on the SAME window.

    Sr is the supplied reference saddle.
    S and T are the actual adjacent pair.
    zS and zT are their actual D33 roots.

    No amplitude zero, new saddle or new
    cut is selected. -/
theorem eventually_a49_same_window_rooms
    (t₀ M A B : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hB : 0 < B) :

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (ec er e : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        er ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        ∀ {lam lamPrev δ m X J d U : ℝ}

          (Sr : TempoA16Saddle er lam)
          (S : TempoA16Saddle e lam)
          (T : TempoA16Saddle e lamPrev)

          (fS fT : ℝ → ℝ)
          (zS zT : ℂ),

          |Sr.a| ≤ A*er^3 →

          |S.a| ≤ A*e^3 →
          |T.a| ≤ A*e^3 →

          S.a ≤ T.a →

          -- Explicit reference margin.

          -(17/24)*B^2*er^3 ≤ Sr.a →

          -- The original A44 geometry.

          A44PhysicalCutData
            S fS δ m X J d U →

          A44PhysicalCutData
            T fT δ m X J d U →

          -- Exact receipts of the D33 roots.

          (7/16:ℝ)*‖zS‖ ≤
            ‖((B*e:ℝ):ℂ)‖ →

          zS*tempoSaddleH
            S.a S.b S.u S.h S.R e (zS^2) =
              ((B*e:ℝ):ℂ) →

          (7/16:ℝ)*‖zT‖ ≤
            ‖((B*e:ℝ):ℂ)‖ →

          zT*tempoSaddleH
            T.a T.b T.u T.h T.R e (zT^2) =
              ((B*e:ℝ):ℂ) →

          let xS := (c18W S.a S.b zS).re
          let xT := (c18W T.a T.b zT).re

          C28GraphData S fS J m ∧

          C28SaddleRoom
            S xS (B^2/2) (3*B^2) ∧

          C28GraphData T fT J m ∧

          C28SaddleRoom
            T xT (B^2/2) (3*B^2) := by

  obtain ⟨εmax,hεmax,hShift⟩ :=
    a49_uniform_actual_stationary_shift
      A B hA hB

  let σ := min (1/2:ℝ) (εmax/2)

  have hσ : 0 < σ :=
    lt_min (by norm_num) (half_pos hεmax)

  filter_upwards [

    eventually_a48_same_window_safe_slab
      t₀ M A B ht₀ hM hA hB,

    eventually_tempo_tuning_parameter_guards
      t₀ M 128 1 (1/2)
      ht₀ hM (by norm_num)
      (by norm_num) (by norm_num),

    eventually_tempo_physicalEps_small
      t₀ hσ

    ] with q HSlab HWin HSmall

  intro hq ec er e e₀ hcenter hrwin hwin
    lam lamPrev δ m X J d U
    Sr S T fS fT zS zT
    har haS haT hOrder hMargin
    hCutS hCutT
    hzS hstatS hzT hstatT xS xT

  obtain ⟨he,_,_,_,_,_,hRatio,_⟩ :=
    HWin hq ec e hcenter hwin

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have hUp : e ≤ 2*e₀ := by

    have H :=
      (div_le_iff₀ he₀).mp hRatio

    linarith only [H,he₀]

  have hSmall := HSmall hq

  have he1 : e ≤ 1 := by

    have H : e₀ < 1/2 :=
      hSmall.trans_le (min_le_left _ _)

    linarith only [hUp,H]

  have heMax : e < εmax := by

    have H : e₀ < εmax/2 :=
      hSmall.trans_le (min_le_right _ _)

    linarith only [hUp,H]

  -- A48 transports the supplied margin.

  obtain ⟨_,_,hTransport⟩ :=
    HSlab hq ec er e
      hcenter hrwin hwin Sr S har haS

  obtain ⟨hSafeS,hPrev⟩ :=
    hTransport hMargin

  have hSafeT :
      -(3/4)*B^2*e^3 ≤ T.a :=
    hPrev T hOrder

  -- Same pointwise construction for each
  -- member of the supplied adjacent pair.

  have hOne {l : ℝ}
      (R : TempoA16Saddle e l)
      (f : ℝ → ℝ)
      (z : ℂ)

      (hCut :
        A44PhysicalCutData
          R f δ m X J d U)

      (ha : |R.a| ≤ A*e^3)

      (hSafe :
        -(3/4)*B^2*e^3 ≤ R.a)

      (hz :
        (7/16:ℝ)*‖z‖ ≤
          ‖((B*e:ℝ):ℂ)‖)

      (hstat :
        z*tempoSaddleH
          R.a R.b R.u R.h R.R e (z^2) =
            ((B*e:ℝ):ℂ)) :

      C28GraphData R f J m ∧

      C28SaddleRoom
        R (c18W R.a R.b z).re
        (B^2/2) (3*B^2) := by

    obtain ⟨hShiftLo,hShiftHi⟩ :=
      hShift R z he he1 heMax
        ha hz hstat

    have hpos : 0 ≤ B^2*e^3 := by
      positivity

    have hLower :
        (B^2/2)*e^3 ≤
          (c18W R.a R.b z).re := by

      nlinarith only [
        hShiftLo,hSafe,hpos]

    exact ⟨
      a45_c28_graph_data hCut,
      ⟨hLower,hShiftHi⟩⟩

  obtain ⟨hGS,hRS⟩ :=
    hOne S fS zS hCutS
      haS hSafeS hzS hstatS

  obtain ⟨hGT,hRT⟩ :=
    hOne T fT zT hCutT
      haT hSafeT hzT hstatT

  exact ⟨hGS,hRS,hGT,hRT⟩

end
end Nuttall.DeficitII
