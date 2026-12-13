import Nuttall.DeficitIIReferenceToCentral
import Nuttall.DeficitIILiteralUpperWindowAssembly
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Literal A61 conclusions, attached to
    the supplied actual stationary point. -/
def A62UpperWindowData
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (f : ℝ → ℝ)
    (z : ℂ) : Prop :=

  let B := 2*Real.log 2
  let D := 3*B^2

  let Cplus :=
    ‖c12Normalizer‖*
      (36*(D+5)^(7/4:ℝ))

  let w := c18W S.a S.b z
  let W := c14Window q w.im
  let ν := a51CentralDensity S q f w

  let φ :=
    c18LiteralPhi
      S.a S.b S.u S.h S.R lam e f

  let Nstar :=
    a54CentralNormalizer S q f w

  W ⊆ Ioc S.b (S.b+26*e^2) ∧

  AEStronglyMeasurable ν
    (volume.restrict W) ∧

  (∀ y ∈ W,

    (c13Action e φ
      (cartPoint w.re y)).re ≤

      (c13Action e φ
        (cartPoint w.re w.im)).re -
          (y-w.im)^2/(16*7)) ∧

  IntegrableOn ν W volume ∧

  (‖c12Normalizer‖/2)*
    Real.exp (-10*(D+8))*
    (Nstar/(q:ℝ)) ≤

      c8AbsMass volume ν W ∧

  c8AbsMass volume ν W ≤

    Cplus*Nstar*
      Real.sqrt
        (Real.pi/((q:ℝ)/(16*7)))

/-- ONE common A61 threshold for both
    members of the actual A59 pair.

    No saddle producer is called. -/
theorem eventually_a62_same_pair_windows
    (t₀ r : ℝ)
    (α : ℂ)

    (ht₀ : 0 < t₀)
    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hα : α^2 = I)

    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀) :

    let B := 2*Real.log 2
    let M := 2*B^2
    let A := tempoA16Band M+1
    let c := B^2/2
    let D := 3*B^2

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (j : Fin 5)
        (er e : ℝ),

        let e₀ :=
          tempoPhysicalEps q hq t₀

        let p :=
          tempoCandidateRank W
            (tempoA16U W) q j.val

        |er-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (er-10/(q:ℝ))
          (er+10/(q:ℝ)) →

        ∀ {δ m X J d U s ND : ℝ}

          (S : TempoA16Saddle e
            ((p:ℝ)/(q:ℝ)))

          (T : TempoA16Saddle e
            (((p-1:ℕ):ℝ)/(q:ℝ)))

          (fS fT : ℝ → ℝ)
          (zS zT : ℂ),

          0 < m →

          |S.a| ≤ A*e^3 →
          |T.a| ≤ A*e^3 →

          A44PhysicalCutData
            S fS δ m X J d U →

          A44PhysicalCutData
            T fT δ m X J d U →

          A52StationaryData S fS zS B →
          A52StationaryData T fT zT B →

          A59D33WindowData
            S fS zS B r s ND α →

          A59D33WindowData
            T fT zT B r s ND α →

          C28SaddleRoom
            S (c18W S.a S.b zS).re c D →

          C28SaddleRoom
            T (c18W T.a T.b zT).re c D →

          A62UpperWindowData S q fS zS ∧
          A62UpperWindowData T q fT zT := by

  intro B M A c D

  have hM : 0 ≤ M := by
    unfold M
    positivity

  have hA : 0 ≤ A := by
    unfold A tempoA16Band tempoA16L
    positivity

  -- A61 is obtained ONCE, with the
  -- actual common radius from A59.

  have HLocal :=
    eventually_a61_literal_upper_window
      t₀ M A r α
      ht₀ hM hA hr hr1 hα

  filter_upwards [

    eventually_a56_five_rank_indices
      t₀ W hW,

    HLocal

    ] with q HIndex H61

  intro hq j er e e₀ p
    hcenter hwin
    δ m X J d U s ND
    S T fS fT zS zT
    hm haS haT
    hCutS hCutT
    hDataS hDataT
    hDiskS hDiskT
    hRoomS hRoomT

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  obtain ⟨_,hNearS,hNearT⟩ :=
    HIndex hq j

  have hNS :
      |(p:ℝ)/(q:ℝ)-
        (1+e₀*tempoA16CentralU e₀)|
          ≤ 10/(q:ℝ) :=

    hNearS.trans
      (div_le_div_of_nonneg_right
        (by norm_num) hqR.le)

  have hNT :
      |((p-1:ℕ):ℝ)/(q:ℝ)-
        (1+e₀*tempoA16CentralU e₀)|
          ≤ 10/(q:ℝ) :=

    hNearT.trans
      (div_le_div_of_nonneg_right
        (by norm_num) hqR.le)

  -- Exactly the original rank-p member.

  have hUpperS :=
    H61 hq er e
      ((p:ℝ)/(q:ℝ))
      hcenter hwin hNS
      S fS zS
      hm haS hCutS hDataS hDiskS hRoomS

  -- Exactly the original predecessor.

  have hUpperT :=
    H61 hq er e
      (((p-1:ℕ):ℝ)/(q:ℝ))
      hcenter hwin hNT
      T fT zT
      hm haT hCutT hDataT hDiskT hRoomT

  exact ⟨hUpperS,hUpperT⟩

end
end Nuttall.DeficitII
