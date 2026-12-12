import Nuttall.DeficitISecondOrderArithmetic
import Mathlib.Algebra.Order.Floor.Semiring

/-! Tempo.tex §10: exact Lambert scale and uniform rank rounding.
The equation and u → 1 are inputs; no RR or sign witness is assumed. -/
namespace Nuttall.DeficitII

open Filter
open scoped Topology

noncomputable section

/-- The full two-sided expansion follows from the exact real equation. -/
theorem tendsto_lambert_log_residual (W : ℕ → ℝ) (c : ℝ)
    (hW : ∀ᶠ q : ℕ in atTop, 0 < W q)
    (heq : ∀ᶠ q : ℕ in atTop,
      W q + Real.log (W q) = Real.log (q : ℝ) + c) :
    Tendsto (fun q : ℕ => W q -
      (Real.log (q : ℝ) - Real.log (Real.log (q : ℝ)) + c))
      atTop (𝓝 0) := by
  have hL : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hWi : Tendsto W atTop atTop := by
    apply tendsto_atTop.2
    intro b
    let k := max b (1 : ℝ)
    filter_upwards [hW, heq,
      hL.eventually (eventually_gt_atTop (k + Real.log k - c))]
      with q hw hE hlarge
    change b ≤ W q
    by_contra! hbad
    have hk : W q ≤ k := hbad.le.trans (le_max_left _ _)
    have hl := Real.log_le_log hw hk
    linarith only [hE, hlarge, hk, hl]
  have hlogW :
      Tendsto (fun q : ℕ => Real.log (W q) / W q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hWi
  have hc : Tendsto (fun q : ℕ => c / W q) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := c)).div_atTop hWi
  have hratio :
      Tendsto (fun q : ℕ => Real.log (q : ℝ) / W q) atTop (𝓝 1) := by
    have H := ((tendsto_const_nhds (x := (1 : ℝ))).add hlogW).sub hc
    simp only [add_zero, sub_zero] at H
    refine H.congr' ?_
    filter_upwards [hW, heq] with q hw hE
    change 1 + Real.log (W q) / W q - c / W q =
      Real.log (q : ℝ) / W q
    field_simp [hw.ne'] <;> linarith only [hE]
  have hlogratio :
      Tendsto (fun q : ℕ => Real.log (Real.log (q : ℝ) / W q))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  refine hlogratio.congr' ?_
  filter_upwards [hW, heq,
    hL.eventually (eventually_gt_atTop (0 : ℝ))]
    with q hw hE hl
  change Real.log (Real.log (q : ℝ) / W q) =
    W q - (Real.log (q : ℝ) - Real.log (Real.log (q : ℝ)) + c)
  rw [Real.log_div hl.ne' hw.ne']
  linarith only [hE]

def tempoLambertOffset (t₀ : ℝ) : ℝ :=
  5/4 - Real.log (4*Real.pi) - 4*t₀

def tempoSaddleC : ℝ := 9/4 - 2*Real.log 2

def tempoScaleDenom (W u : ℕ → ℝ) (q : ℕ) : ℝ :=
  W q + Real.log (u q) + 1 - tempoSaddleC

/-- Cancellation of the exact constants, not just leading orders. -/
theorem tempo_offset_cancel (t₀ : ℝ) :
    tempoLambertOffset t₀ + 1 - tempoSaddleC =
      -Real.log Real.pi - 4*t₀ := by
  have h4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  unfold tempoLambertOffset tempoSaddleC
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne', h4]
  ring

/-- The unrounded denominator has exactly the L(q)-4t₀ scale. -/
theorem tendsto_tempo_scale_residual (W u : ℕ → ℝ) (t₀ : ℝ)
    (hW : ∀ᶠ q : ℕ in atTop, 0 < W q)
    (heq : ∀ᶠ q : ℕ in atTop,
      W q + Real.log (W q) =
        Real.log (q : ℝ) + tempoLambertOffset t₀)
    (hu : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun q : ℕ => tempoScaleDenom W u q -
      (Nuttall.DeficitI.secondOrderWindowDenom 0 (q : ℝ) - 4*t₀))
      atTop (𝓝 0) := by
  have hWres :=
    tendsto_lambert_log_residual W (tempoLambertOffset t₀) hW heq
  have hlu :
      Tendsto (fun q : ℕ => Real.log (u q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hu
  have H := hWres.add hlu
  simp only [add_zero] at H
  refine H.congr' (Eventually.of_forall fun q => ?_)
  change W q - (Real.log (q : ℝ) - Real.log (Real.log (q : ℝ)) +
      tempoLambertOffset t₀) + Real.log (u q) =
    tempoScaleDenom W u q -
      (Nuttall.DeficitI.secondOrderWindowDenom 0 (q : ℝ) - 4*t₀)
  unfold tempoScaleDenom Nuttall.DeficitI.secondOrderWindowDenom
  linarith only [tempo_offset_cancel t₀]

/-- Finite rounding bound for any of the five candidate ranks.
All subtractions of ranks in denominators are real. -/
theorem tempo_rank_rounding_bound {q p j : ℕ} {A : ℝ}
    (hA : 0 < A) (hq : 8*A ≤ (q : ℝ)) (hj : j ≤ 4)
    (hp : p = ⌊(q : ℝ)*(1+1/A)⌋₊ + j) :
    q < p ∧ 0 < (q : ℝ)/((p : ℝ)-(q : ℝ)) ∧
      (p : ℝ) = (q : ℝ) +
        (q : ℝ)/((q : ℝ)/((p : ℝ)-(q : ℝ))) ∧
      |(q : ℝ)/((p : ℝ)-(q : ℝ)) - A| ≤ 8*A^2/(q : ℝ) := by
  let X : ℝ := (q : ℝ)*(1+1/A)
  let n : ℕ := ⌊X⌋₊
  let d : ℝ := (p : ℝ) - ((q : ℝ)+(q : ℝ)/A)
  have hq0 : 0 < (q : ℝ) := by linarith only [hq,hA]
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hX : X = (q : ℝ)+(q : ℝ)/A := by dsimp [X]; ring
  have hpR : (p : ℝ) = (n : ℝ)+(j : ℝ) := by
    exact_mod_cast (show p = n+j from hp)
  have hjR : (j : ℝ) ≤ 4 := by exact_mod_cast hj
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hnLo : (n : ℝ) ≤ X := Nat.floor_le hX0
  have hnHi : X < (n : ℝ)+1 := Nat.lt_floor_add_one X
  have hdLo' : -1 < d := by
    dsimp only [d]
    linarith only [hpR,hX,hnHi,hj0]
  have hdLo : -4 ≤ d := by linarith only [hdLo']
  have hdHi : d ≤ 4 := by
    dsimp only [d]
    linarith only [hpR,hX,hnLo,hjR]
  have hd : |d| ≤ 4 := abs_le.mpr ⟨hdLo,hdHi⟩
  have hhalf : (q : ℝ)/2 ≤ (q : ℝ)+A*d := by
    have H := mul_le_mul_of_nonneg_left hdLo hA.le
    nlinarith only [H,hq]
  have hT : 0 < (q : ℝ)+A*d :=
    (half_pos hq0).trans_le hhalf
  have hprod :
      A*((p : ℝ)-(q : ℝ)) = (q : ℝ)+A*d := by
    dsimp only [d]
    field_simp [hA.ne'] <;> ring
  have hdiff : 0 < (p : ℝ)-(q : ℝ) := by
    by_contra! hbad
    have H := mul_nonpos_of_nonneg_of_nonpos hA.le hbad
    linarith only [H,hprod,hT]
  let D : ℝ := (q : ℝ)/((p : ℝ)-(q : ℝ))
  have hD0 : 0 < D := div_pos hq0 hdiff
  have hD' : D = (q : ℝ)*A/((q : ℝ)+A*d) := by
    rw [← hprod]
    dsimp only [D]
    field_simp [hA.ne',hdiff.ne'] <;> ring
  have hD : D-A = -(A^2*d)/((q : ℝ)+A*d) := by
    rw [hD']
    field_simp [hT.ne'] <;> ring
  have hpq : q < p := by exact_mod_cast (sub_pos.mp hdiff)
  refine ⟨hpq,hD0,?_,?_⟩
  · change (p : ℝ) = (q : ℝ)+(q : ℝ)/D
    dsimp only [D]
    field_simp [hq0.ne',hdiff.ne'] <;> ring
  · change |D-A| ≤ 8*A^2/(q : ℝ)
    rw [hD,abs_div,abs_neg,abs_mul,
      abs_of_nonneg (sq_nonneg A),abs_of_pos hT]
    calc
      _ ≤ A^2*4/((q : ℝ)+A*d) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd (sq_nonneg A)) hT.le
      _ ≤ A^2*4/((q : ℝ)/2) :=
        div_le_div_of_nonneg_left
          (by positivity) (half_pos hq0) hhalf
      _ = _ := by field_simp [hq0.ne'] <;> ring

/-- The required scale guards are derived from the residual,
not postulated as additional asymptotic hypotheses. -/
theorem eventually_tempo_scale_guards (A : ℕ → ℝ) (t₀ : ℝ)
    (hres : Tendsto (fun q : ℕ => A q -
      (Nuttall.DeficitI.secondOrderWindowDenom 0 (q : ℝ)-4*t₀))
      atTop (𝓝 0)) :
    ∀ᶠ q : ℕ in atTop, 0 < (q : ℝ) ∧ 0 < A q ∧
      A q ≤ 2*Real.log (q : ℝ) ∧ 8*A q ≤ (q : ℝ) := by
  let L (q : ℕ) := Real.log (q : ℝ)
  let c := Real.log Real.pi + 4*t₀
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL :
      Tendsto (fun q : ℕ => Real.log (L q)/L q)
        atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hSq :
      Tendsto (fun q : ℕ => L q^2/(q : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  filter_upwards [
    hL.eventually (eventually_ge_atTop (1 : ℝ)),
    hL.eventually (eventually_gt_atTop (2*(c+1))),
    hL.eventually (eventually_ge_atTop (1-c)),
    (tendsto_order.1 hLL).2 (1/2) (by norm_num),
    (tendsto_order.1 hres).1 (-1) (by norm_num),
    (tendsto_order.1 hres).2 1 (by norm_num),
    (tendsto_order.1 hSq).2 (1/16) (by norm_num),
    eventually_gt_atTop (0 : ℕ)]
    with q h1 hbig hcap hLLq hElo hEhi hsmall hq
  have hLp : 0 < L q := zero_lt_one.trans_le h1
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hlogUpper := (div_lt_iff₀ hLp).1 hLLq
  have hlogLower := Real.log_nonneg h1
  have heLo : -1 < A q - (L q - Real.log (L q) - c) := by
    dsimp only [L,c,Nuttall.DeficitI.secondOrderWindowDenom]
      at hElo ⊢
    linarith only [hElo]
  have heHi : A q - (L q - Real.log (L q) - c) < 1 := by
    dsimp only [L,c,Nuttall.DeficitI.secondOrderWindowDenom]
      at hEhi ⊢
    linarith only [hEhi]
  have hA0 : 0 < A q := by
    linarith only [heLo,hbig,hlogUpper]
  have hAup : A q ≤ 2*L q := by
    linarith only [heHi,hcap,hlogLower]
  have hS := (div_lt_iff₀ hq0).1 hsmall
  have hLs : L q ≤ L q^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) hLp.le]
  exact ⟨hq0,hA0,hAup,by nlinarith only [hAup,hS,hLs]⟩

/-- A rank selection with the given floor offset has an exact (23)
representation, with a uniform error bound.
This does not assert existence of a negative Wronskian. -/
theorem tempo_rounded_rank_asymptotic (W u : ℕ → ℝ) (t₀ : ℝ)
    (hW : ∀ᶠ q : ℕ in atTop, 0 < W q)
    (heq : ∀ᶠ q : ℕ in atTop,
      W q + Real.log (W q) =
        Real.log (q : ℝ) + tempoLambertOffset t₀)
    (hu : Tendsto u atTop (𝓝 1)) (p j : ℕ → ℕ)
    (hp : ∀ᶠ q : ℕ in atTop,
      j q ≤ 4 ∧
      p q = ⌊(q : ℝ)*(1+1/tempoScaleDenom W u q)⌋₊ + j q) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop,
        let L := Nuttall.DeficitI.secondOrderWindowDenom 0 (q : ℝ)
        q < p q ∧ 0 < L-4*t₀+e q ∧
          (p q : ℝ) = (q : ℝ)+(q : ℝ)/(L-4*t₀+e q) ∧
          |e q - (tempoScaleDenom W u q-(L-4*t₀))| ≤
            32*Real.log (q : ℝ)^2/(q : ℝ) := by
  let A := tempoScaleDenom W u
  let L (q : ℕ) :=
    Nuttall.DeficitI.secondOrderWindowDenom 0 (q : ℝ)
  let D (q : ℕ) := (q : ℝ)/((p q : ℝ)-(q : ℝ))
  have hres := tendsto_tempo_scale_residual W u t₀ hW heq hu
  have hguards := eventually_tempo_scale_guards A t₀ hres
  have hb : ∀ᶠ q : ℕ in atTop,
      q < p q ∧ 0 < D q ∧
        (p q : ℝ) = (q : ℝ)+(q : ℝ)/D q ∧
        |D q-A q| ≤ 32*Real.log (q : ℝ)^2/(q : ℝ) := by
    filter_upwards [hguards,hp] with q hg hP
    obtain ⟨hq0,hA0,hAup,hqA⟩ := hg
    obtain ⟨hqp,hD,hpe,hbound⟩ :=
      tempo_rank_rounding_bound hA0 hqA hP.1 hP.2
    have hsq := pow_le_pow_left₀ hA0.le hAup 2
    have hnew :
        8*A q^2/(q : ℝ) ≤ 32*Real.log (q : ℝ)^2/(q : ℝ) := by
      apply div_le_div_of_nonneg_right _ hq0.le
      nlinarith only [hsq]
    exact ⟨hqp,hD,hpe,hbound.trans hnew⟩
  have hSq :
      Tendsto (fun q : ℕ => Real.log (q : ℝ)^2/(q : ℝ))
        atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hround : Tendsto (fun q : ℕ => D q-A q) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcap :
        Tendsto (fun q : ℕ => 32*Real.log (q : ℝ)^2/(q : ℝ))
          atTop (𝓝 0) := by
      simpa only [mul_zero, mul_div_assoc] using
        hSq.const_mul (32 : ℝ)
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ hcap
    filter_upwards [hb] with q H
    simpa only [Real.norm_eq_abs] using H.2.2.2
  let e (q : ℕ) := D q-(L q-4*t₀)
  have he : Tendsto e atTop (𝓝 0) := by
    have H := hround.add hres
    simp only [add_zero] at H
    refine H.congr' (Eventually.of_forall fun q => ?_)
    change (D q-A q)+(A q-(L q-4*t₀)) = e q
    dsimp only [e]
    ring
  refine ⟨e,he,?_⟩
  filter_upwards [hb] with q H
  dsimp only
  have hden :
      Nuttall.DeficitI.secondOrderWindowDenom 0 (q : ℝ)
        -4*t₀+e q = D q := by
    change L q-4*t₀+(D q-(L q-4*t₀)) = D q
    ring
  refine ⟨H.1,?_,?_,?_⟩
  · rw [hden]; exact H.2.1
  · rw [hden]; exact H.2.2.1
  · change |(D q-(L q-4*t₀))-(A q-(L q-4*t₀))| ≤ _
    rw [show (D q-(L q-4*t₀))-(A q-(L q-4*t₀)) =
      D q-A q by ring]
    exact H.2.2.2

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.tendsto_lambert_log_residual
#print axioms Nuttall.DeficitII.tempo_offset_cancel
#print axioms Nuttall.DeficitII.tendsto_tempo_scale_residual
#print axioms Nuttall.DeficitII.tempo_rank_rounding_bound
#print axioms Nuttall.DeficitII.eventually_tempo_scale_guards
#print axioms Nuttall.DeficitII.tempo_rounded_rank_asymptotic
