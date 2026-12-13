import Nuttall.DeficitIIPhysicalPrefactorBudget
import Nuttall.DeficitIICentralAmplitudeScale
import Nuttall.DeficitIIPhaseDerivative20
import Nuttall.DeficitIIFiveRankGeometry
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open scoped Topology

noncomputable section

set_option autoImplicit false

def a47LogCost (q e : ℝ) (P : ℂ) : ℝ :=
  -(Real.log q/2) -
    (3/2)*Real.log e +
      (Complex.log P).re

/-- Uniform normalization budget on the
    actual A44 tuning windows.

    D25/D26 are applied to the supplied
    saddle and stationary root, not to
    independently selected witnesses. -/
theorem eventually_a47_physical_log_cost
    (t₀ M A B Hmax : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hB : 0 < B) :

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (ec e : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        e ≤ 1 →

        ∀ {lam : ℝ}
          (S : TempoA16Saddle e lam)
          (z : ℂ),

          |S.a| ≤ A*e^3 →

          (7/16:ℝ)*‖z‖ ≤
            ‖((B*e:ℝ):ℂ)‖ →

          let P := d17P B
            (c18Params S.a S.b S.u S.h S.R e,z)

          P ≠ 0 ∧

          |Real.log ‖P‖| ≤ d24LogBudget B ∧

          |a47LogCost (q:ℝ) e P|+Hmax ≤
            (B^3/48)*(q:ℝ)*e^4 := by

  let L := d24LogBudget B
  let K := d25JointSize B A

  obtain ⟨r,hr,hPref⟩ :=
    d26_joint_prefactor_budget B hB

  have hK : 0 < K := by
    unfold K d25JointSize
    exact
      (show 0 < 16*B/7 by positivity).trans_le
        (le_max_right _ _)

  have hsmall : 0 < min r 1/(2*K) :=
    div_pos (lt_min hr zero_lt_one)
      (mul_pos (by norm_num) hK)

  filter_upwards [

    eventually_tempo_tuning_parameter_guards
      t₀ M 128 1 (1/2)
      ht₀ hM (by norm_num)
      (by norm_num) (by norm_num),

    eventually_tempo_amplitude_scale
      t₀ (L+Hmax)
      (δ:=B^3/768) (by positivity),

    eventually_tempo_physicalEps_small
      t₀ hsmall

    ] with q Hwin HLam Hsmall

  intro hq ec e e₀ hcenter hwin
    he1 lam S z ha hz P

  obtain ⟨he,_,_,_,_,hRatioLo,hRatioHi,_⟩ :=
    Hwin hq ec e hcenter hwin

  obtain ⟨he₀,_,hmesh,hLam⟩ :=
    HLam hq

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hq1 : (1:ℝ) ≤ (q:ℝ) := by
    exact_mod_cast (show 1 ≤ q from hq)

  have hLo : e₀/2 ≤ e := by
    have H :=
      (le_div_iff₀ he₀).mp hRatioLo
    linarith only [H]

  have hHi : e ≤ 2*e₀ := by
    have H :=
      (div_le_iff₀ he₀).mp hRatioHi
    linarith only [H,he₀]

  -- Actual D25 joint neighborhood.

  have hSize : K*e < min r 1 := by

    have H :=
      (lt_div_iff₀
        (mul_pos (by norm_num) hK)).mp
        (Hsmall hq)

    calc
      K*e ≤ K*(2*e₀) :=
        mul_le_mul_of_nonneg_left
          hHi hK.le
      _ = e₀*(2*K) := by ring
      _ < _ := H

  obtain ⟨hJoint,_⟩ :=
    d25_physical_joint_ball
      (B:=B) (C:=A) (r:=r)
      S hB.le he.le he1 hA ha hz hSize

  obtain ⟨_,_,hPne,hPlog⟩ :=
    hPref _ hJoint

  -- Transfer the reference Lambert
  -- budget to the ACTUAL epsilon.

  have hPow :
      e₀^4 ≤ (2*e)^4 :=
    pow_le_pow_left₀ he₀.le
      (by linarith only [hLo]) 4

  have hScale :
      2*Real.log (q:ℝ)+L+Hmax ≤
        (B^3/48)*(q:ℝ)*e^4 := by

    calc
      _ = 2*Real.log (q:ℝ)+(L+Hmax) :=
        by ring
      _ ≤ |2*Real.log (q:ℝ)+(L+Hmax)| :=
        le_abs_self _
      _ ≤ (B^3/768)*(q:ℝ)*e₀^4 :=
        hLam.le
      _ ≤ (B^3/768)*(q:ℝ)*(2*e)^4 :=
        mul_le_mul_of_nonneg_left
          hPow (by positivity)
      _ = _ := by ring

  -- D18's exact normalization cost.
  -- No assumption on the full amplitude.

  have hmeshE : 1/(q:ℝ) ≤ e :=
    hmesh.trans hLo

  have hlogq : 0 ≤ Real.log (q:ℝ) :=
    Real.log_nonneg hq1

  have hloge : Real.log e ≤ 0 :=
    Real.log_nonpos he.le he1

  have hloglo :
      -Real.log (q:ℝ) ≤ Real.log e := by

    have H :=
      Real.log_le_log
        (one_div_pos.mpr hqR) hmeshE

    rwa [one_div,Real.log_inv] at H

  have hCost :
      |a47LogCost (q:ℝ) e P| ≤
        2*Real.log (q:ℝ)+L := by

    unfold a47LogCost
    rw [Complex.log_re]

    obtain ⟨hPL,hPR⟩ :=
      abs_le.mp hPlog

    exact abs_le.mpr
      ⟨by linarith only [
          hlogq,hloge,hloglo,hPL],
       by linarith only [
          hlogq,hloge,hloglo,hPR]⟩

  exact ⟨hPne,hPlog,
    (show |a47LogCost (q:ℝ) e P| + Hmax ≤ 2*Real.log (q:ℝ)+L+Hmax by linarith only [hCost]).trans hScale⟩

end
end Nuttall.DeficitII
