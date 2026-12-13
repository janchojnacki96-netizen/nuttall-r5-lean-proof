import Nuttall.DeficitIICentralLiteralMass
import Nuttall.DeficitIIMiddleNormalizedBudget
import Nuttall.DeficitIIFiveRankCentralDecay

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

theorem c32_central_mass_receipt
    {e lam A c D m η δ K : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (χ : ℝ → ℝ)
    (xstar ystar A₀ Cₚ : ℝ)
    (J : NNReal)
    (P : ℂ)

    (G : C27ScalarGuards
      A c D (J:ℝ) m η δ K e)

    (hq : 0 < q)
    (hc : 0 < c)
    (hD : 0 ≤ D)
    (hm : 0 < m)
    (hη : 0 < η)
    (hδ : 0 < δ)
    (hK : 0 < K)

    (hδu : δ ≤ 1/2)
    (hδdepth : 2*δ ≤ m*η)

    (hroot :
      (D+6*(J:ℝ)+7)*(D*(1+1/m)) ≤ K^2)

    (ha : |S.a| ≤ A*e^3)

    (hGraph :
      C28GraphData S χ (J:ℝ) m)

    (hRoom :
      C28SaddleRoom S xstar c D)

    (hlarge :
      32 ≤ 4*(q:ℝ)*c*e^4)

    (hscale3 : 1 ≤ (q:ℝ)*e^3)
    (hse : c13Scale (q:ℝ) ≤ e)

    (hP : P ≠ 0)
    (hPlog : Real.log ‖P‖ ≤ Cₚ) :

    let φ :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ

    let ν :=
      c14GlobalDensity q e S.b xstar χ
        (c18LiteralG
          S.a S.b S.u S.h S.R lam e χ)
        (calibratedMellinLevel
          S.a S.u S.h S.R lam e)

    let V := Icc (-S.b) S.b
    let L := D+6*(J:ℝ)+7
    let k := c*Real.log 2

    let Sstar :=
      c13Action e φ (cartPoint xstar ystar)

    let C₀ :=
      ((J:ℝ)+1) *
        (‖c12Normalizer‖ *
          (36*(L+4)^(7/4:ℝ)))

    let Cmid := 6*C₀

    AEStronglyMeasurable ν
      (volume.restrict V) →

    -A₀ ≤ tempoLogAmplitude
      (q:ℝ) e Sstar (Complex.log P) →

    IntegrableOn ν V volume ∧

    c8AbsMass volume ν V ≤
      Cmid*Real.exp
        (-k/c13Scale (q:ℝ)) ∧

    c8AbsMass volume ν V /
      Real.exp ((q:ℝ)*Sstar.re) ≤

      (Cmid*Real.exp (A₀+Cₚ))*
        Real.exp
          (-k/c13Scale (q:ℝ)) := by

  intro φ ν V L k Sstar C₀ Cmid hMeas hAmp

  have hJ : 0 ≤ (J:ℝ) :=
    NNReal.coe_nonneg J

  have hL : 0 ≤ L := by
    unfold L
    positivity

  have hk : 0 < k :=
    mul_pos hc
      (Real.log_pos (by norm_num))

  obtain ⟨hbudget,_⟩ :=
    c27_actual_saddle_guards S G ha

  -- Actual phase decay: not a hypothesis.
  have hphase :=
    c28_decay_from_guards
      S χ xstar G
      hc hD hJ hm hη hδ hK
      hδu hδdepth hroot ha
      hGraph hRoom

  have hCaps :=
    c26_combined_caps
      S χ xstar D (J:ℝ) m η δ
      G.eps_pos G.eps_le_one hbudget
      hD hJ hm hη
      hδ hδu hδdepth G.central
      hRoom.shift G.collars
      hGraph.ends hGraph.side
      hGraph.lip hGraph.depth

  have hEndCap :
      ∀ y ∈ V,
        ‖correctionPoint S.b xstar e χ y -
          cartPoint S.a S.b‖ ≤ L := by

    intro y hy

    obtain ⟨hright,_,_⟩ :=
      c23_middle_geometry
        S.a S.b xstar e D m y χ
        G.eps_pos hm
        (hGraph.side y hy)
        hRoom.shift
        (hGraph.depth y hy) hy

    exact
      (hCaps y hy
        (correctionX S.b xstar e χ y)
        ⟨hright.le,le_rfl⟩).2.1

  obtain ⟨hI,hRaw,_⟩ :=
    c29_central_literal_mass
      S q χ xstar ystar c k L J
      hq G.eps_pos G.eps_le_one
      hc hk hL hbudget hRoom.lower
      hlarge hGraph.lip hEndCap
      hphase hMeas

  -- Uniform constant: eliminate b from
  -- the mass bound using the A19 box.
  obtain ⟨_,_,_,_,hb3,_⟩ :=
    a19_saddle_box
      S G.eps_le_one hbudget

  have hPow :
      0 ≤ (L+4)^(7/4:ℝ) :=
    Real.rpow_nonneg
      (by linarith only [hL]) _

  have hC₀ : 0 ≤ C₀ := by
    unfold C₀
    exact mul_nonneg
      (add_nonneg hJ zero_le_one)
      (mul_nonneg (norm_nonneg _)
        (mul_nonneg (by norm_num) hPow))

  have hCmid : 0 ≤ Cmid :=
    mul_nonneg (by norm_num) hC₀

  have hMass :
      c8AbsMass volume ν V ≤
        Cmid*Real.exp (-k*(q:ℝ)*e^4) := by

    refine hRaw.trans ?_

    apply mul_le_mul_of_nonneg_right
      _ (Real.exp_pos _).le

    unfold Cmid

    exact mul_le_mul_of_nonneg_right
      (by linarith only [hb3]) hC₀

  obtain ⟨hRawScale,hNormalized⟩ :=
    c31_normalized_middle_budget
      q e k Cmid A₀ Cₚ
      (c8AbsMass volume ν V)
      Sstar P
      hq G.eps_pos hk hCmid hP
      hscale3 hse hAmp hPlog hMass

  exact ⟨hI,hRawScale,hNormalized⟩

end
end Nuttall.DeficitII
