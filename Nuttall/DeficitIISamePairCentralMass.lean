import Nuttall.DeficitIISameCutCentralMass
import Nuttall.DeficitIICorrectionGraphHandoff
import Nuttall.DeficitIIPhysicalLogAmplitudeBudget
import Nuttall.DeficitIIMiddleNormalizedBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Actual regular prefactor at the
    supplied D33 stationary coordinate. -/
def a51PhysicalPrefactor
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ) : ℂ :=

  d17P (2*Real.log 2)
    (c18Params
      S.a S.b S.u S.h S.R e,z)

/-- Uniform central mass of BOTH
    actual A44 correction contours.

    The A49 room and A50 decay are consumed
    on exactly the supplied cuts.

    No new saddle, graph or root is chosen. -/
theorem eventually_a51_same_pair_central_mass
    (t₀ M A m : ℝ)
    (J : NNReal)

    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hm : 0 < m) :

    let B := 2*Real.log 2
    let c := B^2/2
    let D := 3*B^2
    let k := c*Real.log 2

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (ec e : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        -- The stronger A44 bound is 9.
        1 ≤ (q:ℝ)*e^3 →

        ∀ {lam lamPrev δA X d U : ℝ}

          (S : TempoA16Saddle e lam)
          (T : TempoA16Saddle e lamPrev)

          (fS fT : ℝ → ℝ)
          (zS zT : ℂ),

          |S.a| ≤ A*e^3 →
          |T.a| ≤ A*e^3 →

          A44PhysicalCutData
            S fS δA m X (J:ℝ) d U →

          A44PhysicalCutData
            T fT δA m X (J:ℝ) d U →

          -- Actual D33 size receipts.
          (7/16:ℝ)*‖zS‖ ≤
            ‖((B*e:ℝ):ℂ)‖ →

          (7/16:ℝ)*‖zT‖ ≤
            ‖((B*e:ℝ):ℂ)‖ →

          let wS := c18W S.a S.b zS
          let wT := c18W T.a T.b zT

          -- Actual A49 rooms.
          C28SaddleRoom S wS.re c D →
          C28SaddleRoom T wT.re c D →

          -- Actual A50 decay.
          c28CentralDecay S fS wS.re k →
          c28CentralDecay T fT wT.re k →

          A51CentralMassData
            S q fS wS
            (a51PhysicalPrefactor S zS)
            c D (J:ℝ) (d24LogBudget B) ∧

          A51CentralMassData
            T q fT wT
            (a51PhysicalPrefactor T zT)
            c D (J:ℝ) (d24LogBudget B) := by

  intro B c D k

  have hB : 0 < B := by
    unfold B
    exact mul_pos
      (by norm_num)
      (Real.log_pos (by norm_num))

  have hc : 0 < c := by
    unfold c
    positivity

  have hD : 0 ≤ D := by
    unfold D
    positivity

  have hJ : 0 ≤ (J:ℝ) :=
    NNReal.coe_nonneg J

  -- One common C27 packet for both ranks.

  obtain ⟨η,hη,δ,hδ,K,hK,
    hδu,hδdepth,hroot,hGuards⟩ :=
    eventually_c27_caps_guards
      t₀ M A c D (J:ℝ) m
      ht₀ hM hA hc hD hJ hm

  have hQuartic : 0 < 8/c := by
    positivity

  filter_upwards [

    hGuards,

    eventually_c31_window_scale
      t₀ M ht₀ hM,

    eventually_a47_physical_log_cost
      t₀ M A B 0 ht₀ hM hA hB,

    eventually_mellin_quartic_buffer
      (8/c) hQuartic,

    eventually_tempo_tuning_parameter_guards
      t₀ M 128 1 (1/2)
      ht₀ hM (by norm_num)
      (by norm_num) (by norm_num)

    ] with q HG HS HP HQ HW

  intro hq ec e e₀ hcenter hwin hscale3
    lam lamPrev δA X d U
    S T fS fT zS zT
    haS haT hCutS hCutT
    hzS hzT wS wT
    hRoomS hRoomT hDecayS hDecayT

  have G :=
    HG hq ec e hcenter hwin

  have hse :=
    HS hq ec e hcenter hwin

  -- Actual physical Lambert coordinate.

  obtain ⟨_,ht,_,_,_,_,_,hE,_⟩ :=
    HW hq ec e hcenter hwin

  let t := tempoPhysicalTime q e

  have ht' : 0 < t := ht

  have hX :
      0 < Real.pi*Real.exp (4*t) :=
    mul_pos Real.pi_pos
      (Real.exp_pos _)

  have hπ :
      Real.pi ≤ Real.pi*Real.exp (4*t) := by

    simpa only [mul_one] using

      mul_le_mul_of_nonneg_left
        (Real.one_le_exp
          (show 0 ≤ 4*t by
            linarith only [ht']))
        Real.pi_pos.le

  have hBuf :
      8/c ≤ (q:ℝ)*e^4 := by

    have H := HQ hq hX hπ

    change
      8/c ≤ (q:ℝ)*
        (tempoCommonEps q hq t)^4 at H

    rwa [show
      tempoCommonEps q hq t = e
        from hE] at H

  have hlarge :
      32 ≤ 4*(q:ℝ)*c*e^4 := by

    have H :=
      (div_le_iff₀ hc).mp hBuf

    nlinarith only [H]

  -- Universal pointwise adapter:
  -- SAME scalar packet, supplied saddle,
  -- supplied graph, supplied root.

  have hOne {l : ℝ}

      (R : TempoA16Saddle e l)
      (f : ℝ → ℝ)
      (z : ℂ)

      (ha : |R.a| ≤ A*e^3)

      (hCut :
        A44PhysicalCutData
          R f δA m X (J:ℝ) d U)

      (hz :
        (7/16:ℝ)*‖z‖ ≤
          ‖((B*e:ℝ):ℂ)‖)

      (hRoom :
        C28SaddleRoom
          R (c18W R.a R.b z).re c D)

      (hDecay :
        c28CentralDecay
          R f (c18W R.a R.b z).re k) :

      A51CentralMassData
        R q f (c18W R.a R.b z)
        (a51PhysicalPrefactor R z)
        c D (J:ℝ) (d24LogBudget B) := by

    -- A47a: actual D26 prefactor budget.
    -- No full log-amplitude bound used.

    obtain ⟨hPne,hPabs,_⟩ :=
      HP hq ec e hcenter hwin
        G.eps_le_one R z ha hz

    have hPlog :
        Real.log
          ‖a51PhysicalPrefactor R z‖ ≤
            d24LogBudget B :=

      (le_abs_self _).trans hPabs

    exact a51_central_mass_from_decay
      R q f
      (c18W R.a R.b z)
      (a51PhysicalPrefactor R z)
      J G
      hq hc hD hm hη
      hδ hδu hδdepth ha
      (a45_c28_graph_data hCut)
      hRoom hDecay
      hlarge hscale3 hse
      hPne hPlog

  -- Exactly the two original A44 members.

  exact ⟨
    hOne S fS zS
      haS hCutS hzS hRoomS hDecayS,

    hOne T fT zT
      haT hCutT hzT hRoomT hDecayT⟩

end
end Nuttall.DeficitII
