import Nuttall.DeficitIISameWindowSaddleRooms
import Nuttall.DeficitIICentralEventualGuards
import Nuttall.DeficitIIFiveRankCentralDecay
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Uniform central decay for the SAME
    actual A44 adjacent pair.

    A49 supplies both graph and room receipts.
    C27 supplies one common scalar threshold.
    C28 is applied pointwise to both members.

    No second pair, graph, stationary root
    or amplitude center is selected. -/
theorem eventually_a50_same_window_central_decay
    (t₀ M A B J m : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hB : 0 < B)
    (hJ : 0 ≤ J)
    (hm : 0 < m) :

    let c := B^2/2
    let D := 3*B^2
    let k := c*Real.log 2

    0 < k ∧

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

        ∀ {lam lamPrev δA X d U : ℝ}

          (Sr : TempoA16Saddle er lam)
          (S : TempoA16Saddle e lam)
          (T : TempoA16Saddle e lamPrev)

          (fS fT : ℝ → ℝ)
          (zS zT : ℂ),

          |Sr.a| ≤ A*er^3 →

          |S.a| ≤ A*e^3 →
          |T.a| ≤ A*e^3 →

          S.a ≤ T.a →

          -- Supplied reference margin A48.

          -(17/24)*B^2*er^3 ≤ Sr.a →

          -- The original A44 physical cuts.

          A44PhysicalCutData
            S fS δA m X J d U →

          A44PhysicalCutData
            T fT δA m X J d U →

          -- The supplied actual D33 roots.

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

          -- Retain the actual A49 receipts.

          C28GraphData S fS J m ∧

          C28SaddleRoom S xS c D ∧

          C28GraphData T fT J m ∧

          C28SaddleRoom T xT c D ∧

          -- Actual literal central decay.

          c28CentralDecay S fS xS k ∧

          c28CentralDecay T fT xT k := by

  intro c D k

  have hc : 0 < c := by
    unfold c
    positivity

  have hD : 0 ≤ D := by
    unfold D
    positivity

  have hk : 0 < k :=
    mul_pos hc
      (Real.log_pos
        (by norm_num : (1:ℝ)<2))

  refine ⟨hk,?_⟩

  -- Choose C27 constants ONCE.
  -- deltaC is not the physical A44 clearance.

  obtain ⟨ηC,hηC,δC,hδC,K,hK,
    hδu,hδdepth,hroot,hGuards⟩ :=
    eventually_c27_caps_guards
      t₀ M A c D J m
      ht₀ hM hA hc hD hJ hm

  -- Join the two actual eventual thresholds.
  -- No saddle producer is called here.

  filter_upwards [

    eventually_a49_same_window_rooms
      t₀ M A B ht₀ hM hA hB,

    hGuards

    ] with q HRooms HGuards

  intro hq ec er e e₀ hcenter hrwin hwin
    lam lamPrev δA X d U
    Sr S T fS fT zS zT
    har haS haT hOrder hMargin
    hCutS hCutT
    hzS hstatS hzT hstatT xS xT

  -- A49: actual room of the SAME two saddles.
  -- e₀ is a local let, not a function argument.

  obtain ⟨hGS,hRS,hGT,hRT⟩ :=
    HRooms hq ec er e
      hcenter hrwin hwin
      Sr S T fS fT zS zT
      har haS haT hOrder hMargin
      hCutS hCutT
      hzS hstatS hzT hstatT

  -- C27: one common scalar packet.

  have G :=
    HGuards hq ec e hcenter hwin

  -- C28: literal decay for rank p.

  have hDecayS :
      c28CentralDecay S fS xS k :=

    c28_decay_from_guards
      S fS xS G
      hc hD hJ hm
      hηC hδC hK
      hδu hδdepth hroot
      haS hGS hRS

  -- C28: literal decay for rank p-1.
  -- EXACTLY the same scalar constants.

  have hDecayT :
      c28CentralDecay T fT xT k :=

    c28_decay_from_guards
      T fT xT G
      hc hD hJ hm
      hηC hδC hK
      hδu hδdepth hroot
      haT hGT hRT

  exact ⟨hGS,hRS,hGT,hRT,
    hDecayS,hDecayT⟩

end
end Nuttall.DeficitII
