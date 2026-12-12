import Nuttall.DeficitIIReduction
import Nuttall.DeficitIIHankelObstruction
import Nuttall.DeficitIIRankArithmetic
import Nuttall.DeficitIILambertScale

/-! Tempo.tex §§9–10.
All analytic witness input is explicit. -/

namespace Nuttall.DeficitII

open Filter
open scoped Topology

noncomputable section

/-- The actual deficit of the full theta kernel;
cast before subtracting. -/
def tempoActualDeficit (r : ℕ) : ℝ :=
  2 * (r : ℝ) - ((kernelIntegrationOrder r).toNat : ℝ)

/-- The five possible ranks in (22),
with the exact scale at t₀. -/
def tempoCandidateRank (W u : ℕ → ℝ) (q j : ℕ) : ℕ :=
  ⌊(q : ℝ) * (1 + 1 / tempoScaleDenom W u q)⌋₊ + j

/-- Explicit missing input from tracks B–D:
the exact parameter scale, plus a negative signed Hankel
of the full kernel at one of the five ranks.
The point t is positive and may depend on q and rank. -/
def TempoNegativeHankelWitness (t₀ : ℝ) : Prop :=
  ∃ W u : ℕ → ℝ,
    (∀ᶠ q : ℕ in atTop, 0 < W q) ∧
    (∀ᶠ q : ℕ in atTop, W q + Real.log (W q) =
      Real.log (q : ℝ) + tempoLambertOffset t₀) ∧
    Tendsto u atTop (𝓝 1) ∧
    (∀ᶠ q : ℕ in atTop, ∃ j : ℕ, j ≤ 4 ∧
      ∃ t : ℝ, 0 < t ∧
        kernelMinorSign (tempoCandidateRank W u q j) *
          wronskian (psi (2*q))
            (tempoCandidateRank W u q j) t < 0)

/-- Arithmetic terminal bridge: (22) and (23) must hold
for the same sequence p. The strict lower bound on m(r)
uses the finite ENat adapter A1. -/
theorem eventually_tempo_upper_of_selected_rank
    {η t₀ : ℝ}
    (hη : 0 < η) (htgap : 4*t₀ < η/2)
    (p : ℕ → ℕ)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (h23 : ∀ᶠ q : ℕ in atTop,
      (p q : ℝ) = (q : ℝ) +
        (q : ℝ)/(tempoL (q : ℝ)-4*t₀+e q))
    (h22 : ∀ᶠ q : ℕ in atTop,
      ¬ reverseSignRegular (psi (2*q)) (p q)) :
    ∀ᶠ r : ℕ in atTop, 0 < tempoC η r ∧
      tempoActualDeficit r <
        2*(r : ℝ)/tempoC η r := by
  have hT := tendsto_tempoRankChoice η
  filter_upwards [
    eventually_tempo_rank_bridge hη htgap e he,
    hT.eventually h23,
    hT.eventually h22] with r hb hEq hFail

  dsimp only at hb
  obtain ⟨hB,hC,hD,hRank,hRound,hAbsorb⟩ := hb
  let q := tempoRankChoice η r

  have hpr : p q ≤ r :=
    hRank (p q) hEq

  have hm : 2*q < (kernelIntegrationOrder r).toNat :=
    deficitII_two_mul_lt_m_of_not_rr hpr hFail

  have hmR :
      2*(q : ℝ) <
        ((kernelIntegrationOrder r).toNat : ℝ) := by
    exact_mod_cast hm

  have hDelta :
      tempoActualDeficit r <
        2*((r : ℝ)-(q : ℝ)) := by
    unfold tempoActualDeficit
    linarith only [hmR]

  exact ⟨hC, (hDelta.trans hRound).trans_le hAbsorb⟩

/-- Select the offset once, then apply A4 to precisely that rank.
A2 supplies (22) and A4 supplies (23) for the same p. -/
theorem eventually_tempo_upper_of_negative_witness_at
    {η t₀ : ℝ}
    (hη : 0 < η) (htgap : 4*t₀ < η/2)
    (hwit : TempoNegativeHankelWitness t₀) :
    ∀ᶠ r : ℕ in atTop, 0 < tempoC η r ∧
      tempoActualDeficit r <
        2*(r : ℝ)/tempoC η r := by
  classical
  unfold TempoNegativeHankelWitness at hwit
  obtain ⟨W,u,hW,heq,hu,hneg⟩ := hwit
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 hneg

  have hselect (q : ℕ) :
      ∃ j : ℕ, Q ≤ q → j ≤ 4 ∧
        ∃ t : ℝ, 0 < t ∧
          kernelMinorSign (tempoCandidateRank W u q j) *
            wronskian (psi (2*q))
              (tempoCandidateRank W u q j) t < 0 := by
    by_cases hq : Q ≤ q
    · obtain ⟨j,hj⟩ := hQ q hq
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hq h).elim⟩

  let j : ℕ → ℕ := fun q =>
    Classical.choose (hselect q)

  have hj (q : ℕ) (hq : Q ≤ q) :
      j q ≤ 4 ∧
      ∃ t : ℝ, 0 < t ∧
        kernelMinorSign (tempoCandidateRank W u q (j q)) *
          wronskian (psi (2*q))
            (tempoCandidateRank W u q (j q)) t < 0 :=
    Classical.choose_spec (hselect q) hq

  let p : ℕ → ℕ := fun q =>
    tempoCandidateRank W u q (j q)

  have hp : ∀ᶠ q : ℕ in atTop,
      j q ≤ 4 ∧
      p q = ⌊(q : ℝ)*(1+1/tempoScaleDenom W u q)⌋₊
        + j q := by
    filter_upwards [eventually_ge_atTop Q] with q hq
    exact ⟨(hj q hq).1, rfl⟩

  obtain ⟨e,he,hrep⟩ :=
    tempo_rounded_rank_asymptotic W u t₀
      hW heq hu p j hp

  have h23 : ∀ᶠ q : ℕ in atTop,
      (p q : ℝ) = (q : ℝ) +
        (q : ℝ)/(tempoL (q : ℝ)-4*t₀+e q) := by
    filter_upwards [hrep] with q H
    exact H.2.2.1

  have h22 : ∀ᶠ q : ℕ in atTop,
      ¬ reverseSignRegular (psi (2*q)) (p q) := by
    filter_upwards [hrep,eventually_ge_atTop Q]
      with q H hq
    have hp1 : 1 ≤ p q :=
      Nat.succ_le_of_lt ((Nat.zero_le q).trans_lt H.1)

    obtain ⟨t,ht,hn⟩ := (hj q hq).2

    exact
      deficitII_not_reverseSignRegular_of_negative_wronskian
        hp1 ht hn

  exact eventually_tempo_upper_of_selected_rank
    hη htgap p e he h23 h22

/-- For every η choose t₀=η/16, so 0<4t₀<η/2.
Keep denominator positivity for the reciprocal step. -/
theorem eventually_tempo_upper_with_guard
    (hWitness : ∀ t₀ : ℝ, 0 < t₀ →
      TempoNegativeHankelWitness t₀)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop,
      0 < tempoL (r : ℝ)+1-η ∧
      tempoActualDeficit r <
        2*(r : ℝ)/(tempoL (r : ℝ)+1-η) := by
  let t₀ : ℝ := η/16

  have ht₀ : 0 < t₀ :=
    div_pos hη (by norm_num)

  have htgap : 4*t₀ < η/2 := by
    dsimp only [t₀]
    linarith only [hη]

  have H :=
    eventually_tempo_upper_of_negative_witness_at
      hη htgap (hWitness t₀ ht₀)

  filter_upwards [H] with r hr

  have hc : tempoC η r = tempoL (r : ℝ)+1-η := by
    unfold tempoC
    ring

  simpa only [hc] using hr

/-- The literal weak inequality (1) of Tempo.tex,
conditional on the explicit analytic witness. -/
theorem eventually_tempo_deficit_upper_of_negative_witness
    (hWitness : ∀ t₀ : ℝ, 0 < t₀ →
      TempoNegativeHankelWitness t₀)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop,
      2*(r : ℝ)-((kernelIntegrationOrder r).toNat : ℝ) ≤
        2*(r : ℝ)/
          (Real.log (r : ℝ)-
            Real.log (Real.log (r : ℝ))-
            Real.log Real.pi+1-η) := by
  filter_upwards [
    eventually_tempo_upper_with_guard hWitness η hη]
    with r H
  simpa only [
    tempoActualDeficit,
    tempoL,
    Nuttall.DeficitI.secondOrderWindowDenom,
    add_zero] using H.2.le

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.eventually_tempo_upper_of_selected_rank
#print axioms Nuttall.DeficitII.eventually_tempo_upper_of_negative_witness_at
#print axioms Nuttall.DeficitII.eventually_tempo_upper_with_guard
#print axioms Nuttall.DeficitII.eventually_tempo_deficit_upper_of_negative_witness
