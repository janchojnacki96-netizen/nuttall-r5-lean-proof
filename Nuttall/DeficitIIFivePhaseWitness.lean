import Nuttall.DeficitIINegativeWitnessBridge
import Nuttall.DeficitIIPhysicalTime
import Nuttall.DeficitIILiteralFullFredholm
import Nuttall.DeficitIIMellinSignScale
import Nuttall.DeficitIIFirstModeContinuity
import Nuttall.DeficitIIFivePhaseTuning
import Nuttall.DeficitIIPhaseSignBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! A14: one actual rank, one physical time map, one denominator.
The remaining analytic estimates are explicit fields, not axioms. -/

namespace Nuttall.DeficitII
open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

/-- Actual central Lambert parameter; the irrelevant q=0 is totalized. -/
def tempoA14W (t₀ : ℝ) (q : ℕ) : ℝ :=
  if hq : 0 < q then tempoPhysicalW q hq t₀ else 1

abbrev tempoA14Rank
    (t₀ : ℝ) (u : ℕ → ℝ) (q : ℕ) (j : Fin 5) : ℕ :=
  tempoCandidateRank (tempoA14W t₀) u q j.val

def tempoA14Start (t₀ : ℝ) (u : ℕ → ℝ) (q : ℕ) : ℝ :=
  (tempoA14Rank t₀ u q 0 : ℝ)/(q : ℝ)

theorem tempoA14_grid_eq
    (t₀ : ℝ) (u : ℕ → ℝ) (q : ℕ) (j : Fin 5) :
    tempoA14Start t₀ u q + (j.val : ℝ)/(q : ℝ) =
      (tempoA14Rank t₀ u q j : ℝ)/(q : ℝ) := by
  unfold tempoA14Start tempoA14Rank tempoCandidateRank
  simp only [Fin.val_zero, Nat.add_zero, Nat.cast_add, add_div]

abbrev tempoA14D (q : ℕ) (e : ℝ) : ℝ :=
  4*(q : ℝ)*e

abbrev tempoA14Line (q : ℕ) (c e : ℝ) : ℝ :=
  c/tempoA14D q e

abbrev tempoA14Window (q : ℕ) (ec : ℝ) : Set ℝ :=
  Icc (ec-10/(q : ℝ)) (ec+10/(q : ℝ))

def tempoA14Den (q p : ℕ) (c e : ℝ) : ℂ :=
  (firstModeMomentMatrix q p
    (tempoA14D q e) e (tempoA14Line q c e)).det

def tempoA14Q (q p : ℕ) (c e : ℝ) : ℂ :=
  (tempoFullVerticalMatrix q p
    (tempoA14Line q c e) (tempoA14D q e) e).det /
      tempoA14Den q p c e

/-- Exact A11 interface for the quantity whose real part
is estimated by C/D. The weight includes the same
oriented dw/(2πi). -/
theorem tempoA14_Q_eq_7 (q n : ℕ) (c e : ℝ)
    {ℓ : CDFunctional} {γ τ : ℝ → ℂ}
    (H : TempoLiteralMatrixReceipt q (tempoA14D q e) e
      (tempoA14Line q c e) ℓ γ τ)
    (h0 : tempoA14Den q n c e ≠ 0)
    (h1 : tempoA14Den q (n+1) c e ≠ 0)
    (G : ℂ → ℂ) (ell : ℂ) (U : ℂ → Fin 2 → ℂ)
    (hG : ∀ y : ℝ, DifferentiableAt ℂ G (γ y))
    (hU : ∀ y : ℝ, U =ᶠ[𝓝 (γ y)] cdGaugeY ℓ n
      (cdTempoLeftGauge ((q:ℂ)*ell/2))
      (tempoPhaseScalar q G ell)) :
    tempoA14Q q (n+1) c e =
      ∑ k ∈ Finset.range ((n+1)+1),
        (∫ x : Fin k → ℝ,
          (Matrix.of fun i j : Fin k =>
            cdColumnKernel U
              (γ (x i)) (γ (x j))).det *
          (∏ j : Fin k, tempoContourDensity γ τ
            (tempoFredholmWeight q
              (tempoA14D q e) e G ell) (x j))
          ∂Measure.pi (fun _ : Fin k => volume)) /
            (k.factorial : ℂ) :=
  tempo_literal_ratio_U1 H n h0 h1 G ell U hG hU

private theorem tempoA14_time_continuousOn
    (q : ℕ) {s : Set ℝ}
    (hpos : ∀ e ∈ s, 0 < e) :
    ContinuousOn (tempoPhysicalTime q) s := by
  apply continuousOn_of_forall_continuousAt
  intro e he
  have hi : ContinuousAt (fun x : ℝ => 1/x) e :=
    continuousAt_const.div
      continuousAt_id (hpos e he).ne'
  have hl : ContinuousAt
      (fun x : ℝ => Real.log (1/x)) e :=
    (Real.continuousAt_log
      (one_div_pos.mpr (hpos e he)).ne').comp hi
  unfold tempoPhysicalTime
  exact ((continuousAt_const.sub hi).sub hl).div_const 4

/-- B--D must supply these quantitative receipts, for the
literal ranks and quotient, not a detached saddle model. -/
structure TempoA14Analytic
    (q : ℕ) (hq : 0 < q) (t₀ : ℝ)
    (u : ℕ → ℝ) (M c : ℝ) where

  phase : ℝ → ℝ
  phase' : ℝ → ℝ
  theta : Fin 5 → ℝ → ℝ
  theta' : Fin 5 → ℝ → ℝ
  center : Fin 5 → ℝ
  C : ℝ
  κ : ℝ
  κA : ℝ

  C_nonneg : 0 ≤ C
  κ_pos : 0 < κ

  center_close : ∀ j,
    |center j-tempoPhysicalEps q hq t₀| ≤
      M*(tempoPhysicalEps q hq t₀)^3

  phase_deriv : ∀ v ∈ Icc
      (tempoA14Start t₀ u q)
      (tempoA14Start t₀ u q+4/(q:ℝ)),
    HasDerivWithinAt phase (phase' v)
      (Icc (tempoA14Start t₀ u q)
        (tempoA14Start t₀ u q+4/(q:ℝ))) v

  phase_error : ∀ v ∈ Icc
      (tempoA14Start t₀ u q)
      (tempoA14Start t₀ u q+4/(q:ℝ)),
    |phase' v+2*(2*Real.log 2)*(q:ℝ)| ≤
      C*(q:ℝ)*tempoPhysicalEps q hq t₀

  center_match : ∀ j,
    theta j (center j) =
      phase ((tempoA14Rank t₀ u q j : ℝ)/(q:ℝ))

  theta_cont : ∀ j,
    ContinuousOn (theta j) (tempoA14Window q (center j))

  theta_deriv : ∀ j, ∀ e ∈
      Ioo (center j-10/(q:ℝ)) (center j+10/(q:ℝ)),
    HasDerivAt (theta j) (theta' j e) e

  theta_down : ∀ j, ∀ e ∈
      Ioo (center j-10/(q:ℝ)) (center j+10/(q:ℝ)),
    theta' j e ≤ -(κ*(q:ℝ))

  small :
    fivePhaseRadius+4*C*tempoPhysicalEps q hq t₀ ≤ Real.pi

  window : Real.pi ≤ 10*κ

  nonzero : ∀ j, ∀ e ∈ tempoA14Window q (center j),
    tempoA14Den q (tempoA14Rank t₀ u q j) c e ≠ 0

  amp : Fin 5 → ℝ → ℝ
  beta : Fin 5 → ℝ → ℝ
  err : Fin 5 → ℝ → ℝ

  model : ∀ j, ∀ e ∈ tempoA14Window q (center j),
    (tempoA14Q q (tempoA14Rank t₀ u q j) c e).re =
      1+amp j e^2*(1-beta j e^2)+
        2*amp j e*Real.cos (theta j e)+err j e

  odd_budget : ∀ (j : Fin 5) (n : ℤ) (e : ℝ),
    e ∈ tempoA14Window q (center j) →
    theta j e = (2*(n:ℝ)+1)*Real.pi →
    |e-center j| ≤
      (fivePhaseRadius+4*C*tempoPhysicalEps q hq t₀)/
        (κ*(q:ℝ)) →
    |1-amp j e| ≤ κA*beta j e*amp j e ∧
      |err j e| < (1-κA^2)*beta j e^2*amp j e^2

  even_budget : ∀ (j : Fin 5) (k : ℤ) (e : ℝ),
    e ∈ tempoA14Window q (center j) →
    theta j e = 2*(k:ℝ)*Real.pi →
    |e-center j| ≤ Real.pi/(κ*(q:ℝ)) →
    0 ≤ amp j e ∧
      0 ≤ beta j e ∧ beta j e ≤ 1 ∧ |err j e| < 1

/-- Eventual analytic data for all five candidates imply exactly A5's
negative-Hankel witness, not a weaker RR failure or model sign. -/
theorem tempo_negative_witness_of_fivePhase
    (t₀ M c : ℝ)
    (ht₀ : 0 < t₀) (hM : 0 ≤ M) (hc : 128 ≤ c)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 1))
    (hdata : ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      Nonempty (TempoA14Analytic q hq t₀ u M c)) :
    TempoNegativeHankelWitness t₀ := by

  let W := tempoA14W t₀

  have hW : ∀ᶠ q : ℕ in atTop, 0 < W q := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    simpa [W,tempoA14W,hq] using
      tempo_physicalW_pos q hq t₀

  have heq : ∀ᶠ q : ℕ in atTop,
      W q+Real.log (W q) =
        Real.log (q:ℝ)+tempoLambertOffset t₀ := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    simpa [W,tempoA14W,hq] using
      tempo_physicalW_log_eq q hq t₀

  have hs := eventually_tempo_scale_guards
    (tempoScaleDenom W u) t₀
    (tendsto_tempo_scale_residual W u t₀ hW heq hu)

  unfold TempoNegativeHankelWitness
  refine ⟨W,u,hW,heq,hu,?_⟩

  filter_upwards [
    hdata,
    eventually_tempo_tuning_window_physical t₀ M ht₀ hM,
    hs,
    eventually_gt_atTop (0:ℕ)]
    with q hdataq hPhysical hscale hq

  obtain ⟨D⟩ := hdataq hq
  obtain ⟨_,hA,_,hqa⟩ := hscale
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  -- Select the physical rank exactly once.
  obtain ⟨j,n,k,em,ep,_,hem,hep,
    hmphase,hpphase,hmd,hpd⟩ :=
    fivePhase_tune_odd_even
      D.phase D.phase' D.theta D.theta' D.center
      (tempoA14Start t₀ u q)
      (q:ℝ) D.C (tempoPhysicalEps q hq t₀) D.κ
      hqR D.C_nonneg
      (tempo_physicalEps_pos q hq t₀).le D.κ_pos
      D.phase_deriv D.phase_error
      (fun j => by
        rw [tempoA14_grid_eq]
        exact D.center_match j)
      D.theta_cont D.theta_deriv D.theta_down
      D.small D.window

  let p := tempoA14Rank t₀ u q j

  have hj : j.val ≤ 4 := by
    have := j.isLt
    omega

  have hpq : q < p :=
    (tempo_rank_rounding_bound
      (q:=q) (p:=p) (j:=j.val) hA hqa hj rfl).1

  have hp : 1 ≤ p := by omega

  let s := tempoA14Window q (D.center j)
  let t := tempoPhysicalTime q
  let x₀ := tempoA14Line q c

  -- A7: positivity and exact inverse coordinate
  -- throughout the selected closed window.
  have Htime (e : ℝ) (he : e ∈ s) :=
    hPhysical hq (D.center j) e (D.center_close j) he

  have ht : ContinuousOn t s :=
    tempoA14_time_continuousOn q
      (fun e he => (Htime e he).1)

  have hE (e : ℝ) (he : e ∈ s) :
      tempoCommonEps q hq (t e) = e := by
    simpa only [
      tempoCommonEps,tempoPhysicalEps,one_div,t]
      using (Htime e he).2.2.2

  have hD (e : ℝ) (he : e ∈ s) :
      tempoCommonD q hq (t e) = tempoA14D q e := by
    unfold tempoCommonD
    rw [hE e he]

  -- One common original Mellin line.
  have hline (e : ℝ) (he : e ∈ s) :
      tempoCommonD q hq (t e)*x₀ e = c := by
    rw [hD e he]
    change tempoA14D q e*(c/tempoA14D q e) = c

    have hdpos : 0 < tempoA14D q e :=
      mul_pos (mul_pos (by norm_num) hqR)
        (Htime e he).1

    calc
      _ = (c/tempoA14D q e)*tempoA14D q e :=
        mul_comm _ _
      _ = c := div_mul_cancel₀ _ hdpos.ne'

  let F (e : ℝ) := firstModeMomentMatrix q p
    (tempoCommonD q hq (t e))
    (tempoCommonEps q hq (t e)) (x₀ e)

  let Q (e : ℝ) :=
    (tempoFullVerticalMatrix q p (x₀ e)
      (tempoCommonD q hq (t e))
      (tempoCommonEps q hq (t e))).det/(F e).det

  -- A13: continuity of this very denominator.
  have hcont :
      ContinuousOn (fun e => (F e).det.re) s :=
    tempo_firstMode_det_re_continuousOn_commonLine
      hq p hc t x₀ ht hline

  have hnz (e : ℝ) (he : e ∈ s) :
      (F e).det ≠ 0 := by
    dsimp only [F]
    rw [hD e he,hE e he]
    exact D.nonzero j e he

  have hQ (e : ℝ) (he : e ∈ s) :
      Q e = tempoA14Q q p c e := by
    dsimp only [Q,F]
    rw [hD e he,hE e he] <;> rfl

  -- D: actual odd and even phase values.
  have hcosm : Real.cos (D.theta j em) = -1 := by
    rw [hmphase,
      show (2*(n:ℝ)+1)*Real.pi =
        (n:ℝ)*(2*Real.pi)+Real.pi by ring,
      Real.cos_int_mul_two_pi_add_pi]

  have hcosp : Real.cos (D.theta j ep) = 1 := by
    rw [hpphase,
      show 2*(k:ℝ)*Real.pi =
        (k:ℝ)*(2*Real.pi) by ring,
      Real.cos_int_mul_two_pi]

  have hmEq : (Q em).re =
      (1-D.amp j em)^2-
        D.beta j em^2*D.amp j em^2+D.err j em := by
    rw [hQ em hem,D.model j em hem,hcosm]
    ring

  have hpEq : (Q ep).re =
      (1+D.amp j ep)^2-
        D.beta j ep^2*D.amp j ep^2+D.err j ep := by
    rw [hQ ep hep,D.model j ep hep,hcosp]
    ring

  obtain ⟨hclose,hRm⟩ :=
    D.odd_budget j n em hem hmphase hmd

  obtain ⟨hamp,hβ0,hβ1,hRp⟩ :=
    D.even_budget j k ep hep hpphase hpd

  have hm := phaseSign_negative hmEq hclose hRm
  have hP := phaseSign_positive hpEq hamp hβ0 hβ1 hRp

  -- A12: no sign assumption on the denominator.
  have hbad :=
    tempo_not_rr_of_opposite_mellin_quotients
      hq hp t x₀
      (a:=D.center j-10/(q:ℝ))
      (b:=D.center j+10/(q:ℝ))
      (xm:=em) (xp:=ep)
      hem hep
      (Htime em hem).2.1
      (Htime ep hep).2.1
      (fun e he => by
        change 128 ≤ tempoCommonD q hq (t e)*x₀ e
        rw [hline e he]
        exact hc)
      hcont hnz hm hP

  -- Return the actual negative signed Hankel,
  -- not merely failure of RR.
  rcases hbad.1 with h | h
  · exact ⟨j.val,hj,t em,(Htime em hem).2.1,h⟩
  · exact ⟨j.val,hj,t ep,(Htime ep hep).2.1,h⟩

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.tempoA14_grid_eq
#print axioms Nuttall.DeficitII.tempoA14_Q_eq_7
#print axioms Nuttall.DeficitII.tempo_negative_witness_of_fivePhase
