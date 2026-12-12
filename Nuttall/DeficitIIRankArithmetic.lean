import Nuttall.DeficitISecondOrderArithmetic
import Mathlib.Algebra.Order.Floor.Semiring

/-! Tempo.tex §10: the integer choice of q and the opposite rank pullback.
This module is independent of the analytic witness (22) and of RR.
All real deficits are formed after casting the natural indices. -/
namespace Nuttall.DeficitII

open Filter
open scoped Topology

noncomputable section

/-- The two inequalities from the exact natural floor, without truncated
subtraction of ranks. -/
theorem floor_rank_bounds (r : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    let q : ℕ := ⌊(r : ℝ) - (r : ℝ)/B⌋₊
    (r : ℝ)/B ≤ (r : ℝ) - (q : ℝ) ∧
      (r : ℝ) - (q : ℝ) < (r : ℝ)/B + 1 := by
  dsimp only
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hnonneg : 0 ≤ (r : ℝ) - (r : ℝ)/B :=
    sub_nonneg.mpr (div_le_self hr hB)
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one ((r : ℝ) - (r : ℝ)/B)
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Exact finite rank pullback, in the direction required by Part II. -/
theorem rank_le_of_floor_eq {r p q : ℕ} {B D : ℝ}
    (hB : 1 ≤ B) (hD : 0 < D) (hBD : B ≤ D+1)
    (hq : q = ⌊(r : ℝ) - (r : ℝ)/B⌋₊)
    (hp : (p : ℝ) = (q : ℝ) + (q : ℝ)/D) : p ≤ r := by
  have hB0 : 0 < B := by linarith
  have hlow : (r : ℝ)/B ≤ (r : ℝ) - (q : ℝ) := by
    rw [hq]
    exact (floor_rank_bounds r hB).1
  have hdiff : 0 ≤ (r : ℝ) - (q : ℝ) :=
    (div_nonneg (Nat.cast_nonneg r) hB0.le).trans hlow
  have hR : (r : ℝ) ≤ ((r : ℝ)-(q : ℝ))*B := (div_le_iff₀ hB0).1 hlow
  have hprod := mul_le_mul_of_nonneg_left hBD hdiff
  have hqD : (q : ℝ) ≤ ((r : ℝ)-(q : ℝ))*D := by
    nlinarith only [hR, hprod]
  have hdiv := (div_le_iff₀ hD).2 hqD
  exact_mod_cast (show (p : ℝ) ≤ (r : ℝ) by linarith only [hp, hdiv])

/-- The exact denominator product margin absorbs the cost of the floor.
This does not require the existence of an integer p satisfying (23). -/
theorem absorb_floor_error {r q : ℕ} {B C : ℝ}
    (hB : 1 ≤ B) (hC : 0 < C)
    (hgap : B*C ≤ (r : ℝ)*(B-C))
    (hq : q = ⌊(r : ℝ) - (r : ℝ)/B⌋₊) :
    2*((r : ℝ)-(q : ℝ)) < 2*(r : ℝ)/B + 2 ∧
      2*(r : ℝ)/B + 2 ≤ 2*(r : ℝ)/C := by
  have hB0 : 0 < B := by linarith
  have hhi : (r : ℝ) - (q : ℝ) < (r : ℝ)/B + 1 := by
    rw [hq]
    exact (floor_rank_bounds r hB).2
  have hmul : (((r : ℝ)/B+1)*C)*B ≤ (r : ℝ)*B := by
    calc
      _ = ((r : ℝ)/B*B)*C + B*C := by ring
      _ = (r : ℝ)*C + B*C := by rw [div_mul_cancel₀ _ hB0.ne']
      _ ≤ (r : ℝ)*C + (r : ℝ)*(B-C) := by linarith only [hgap]
      _ = _ := by ring
  have hcancel : ((r : ℝ)/B+1)*C ≤ (r : ℝ) := by
    by_contra! hbad
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hbad hB0)
  have hstep := (le_div_iff₀ hC).2 hcancel
  constructor
  · rw [show 2*(r : ℝ)/B = 2*((r : ℝ)/B) by ring]
    linarith only [hhi]
  · rw [show 2*(r : ℝ)/B = 2*((r : ℝ)/B) by ring,
      show 2*(r : ℝ)/C = 2*((r : ℝ)/C) by ring]
    linarith only [hstep]

/-- L_x in Tempo.tex, using exactly the logarithmic scale of Part I. -/
def tempoL (x : ℝ) : ℝ := Nuttall.DeficitI.secondOrderWindowDenom 0 x

def tempoB (η : ℝ) (r : ℕ) : ℝ := tempoL (r : ℝ) + (1-η/2)

def tempoC (η : ℝ) (r : ℕ) : ℝ := tempoL (r : ℝ) + (1-η)

def tempoRankChoice (η : ℝ) (r : ℕ) : ℕ :=
  ⌊(r : ℝ) - (r : ℝ)/tempoB η r⌋₊

/-- Only logarithmic control is reused from Part I. Its opposite rank
pullback is not used. -/
theorem tempoL_gap {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hxlog : 1 ≤ Real.log x) :
    0 ≤ tempoL y - tempoL x ∧ tempoL y - tempoL x ≤ (y-x)/x := by
  have hy : 0 < y := hx.trans_le hxy
  have hlog := (Real.log_le_log_iff hx hy).2 hxy
  have hxlog0 : 0 < Real.log x := zero_lt_one.trans_le hxlog
  have hloglog := (Real.log_le_log_iff hxlog0 (hxlog0.trans_le hlog)).2 hlog
  have hmono : tempoL x ≤ tempoL y :=
    Nuttall.DeficitI.secondOrderWindowDenom_mono (δ := 0) hx hxy hxlog
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hid : y/x-1 = (y-x)/x := by rw [sub_div, div_self hx.ne']
  refine ⟨sub_nonneg.mpr hmono, ?_⟩
  simp only [tempoL, Nuttall.DeficitI.secondOrderWindowDenom, add_zero]
  linarith only [h, hid, hloglog]

/-- For every fixed shift and threshold the logarithmic denominator grows
past that threshold and is bounded above by twice log r. The corresponding
helper in Part I is private, so only this short logarithmic estimate is replayed. -/
private theorem eventually_logDenom_bounds (c K : ℝ) :
    ∀ᶠ r : ℕ in atTop,
      K ≤ tempoL (r : ℝ)+c ∧ tempoL (r : ℝ)+c ≤ 2*Real.log (r : ℝ) := by
  have hL : Tendsto (fun r : ℕ => Real.log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun r : ℕ => Real.log (Real.log (r : ℝ)) / Real.log (r : ℝ))
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  let A := c - Real.log Real.pi
  filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ)),
    hL.eventually (eventually_ge_atTop (2*(K-A))),
    hL.eventually (eventually_ge_atTop A),
    (tendsto_order.1 hLL).2 (1/2) (by norm_num)] with r h1 hbig hA hsmall
  have hL0 : 0 < Real.log (r : ℝ) := zero_lt_one.trans_le h1
  have hLL₁ : Real.log (Real.log (r : ℝ)) < (1/2 : ℝ)*Real.log (r : ℝ) :=
    (div_lt_iff₀ hL0).1 hsmall
  have hLL₀ := Real.log_nonneg h1
  dsimp only [A] at hbig hA
  simp only [tempoL, Nuttall.DeficitI.secondOrderWindowDenom, add_zero]
  exact ⟨by linarith only [hbig, hLL₁], by linarith only [hA, hLL₀]⟩

private theorem eventually_tempoB_bounds (η K : ℝ) :
    ∀ᶠ r : ℕ in atTop, K ≤ tempoB η r ∧ tempoB η r ≤ 2*Real.log (r : ℝ) :=
  eventually_logDenom_bounds (1-η/2) K

private theorem rankChoice_half {η : ℝ} {r : ℕ}
    (hB : 4 ≤ tempoB η r) (hr : 4 ≤ r) :
    (r : ℝ)/2 ≤ (tempoRankChoice η r : ℝ) := by
  have h1 : 1 ≤ tempoB η r := by linarith
  have hhi := (floor_rank_bounds r h1).2
  change (r : ℝ) - (tempoRankChoice η r : ℝ) < (r : ℝ)/tempoB η r+1 at hhi
  have hdiv : (r : ℝ)/tempoB η r ≤ (r : ℝ)/4 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg r) (by norm_num) hB
  have hr' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith only [hhi, hdiv, hr']

/-- The precise floor choice tends to infinity, so a witness or an error
sequence at q can subsequently be pulled back along this choice. -/
theorem tendsto_tempoRankChoice (η : ℝ) : Tendsto (tempoRankChoice η) atTop atTop := by
  apply tendsto_atTop.2
  intro Q
  filter_upwards [eventually_tempoB_bounds η 4, eventually_ge_atTop (4 : ℕ),
    eventually_ge_atTop (2*Q)] with r hB hr hQ
  have hh := rankChoice_half hB.1 hr
  have hQ' : (2 : ℝ)*(Q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hQ
  exact_mod_cast (show (Q : ℝ) ≤ (tempoRankChoice η r : ℝ) by linarith only [hh, hQ'])

/-- The needed one-sided o(1) bound for L_q-L_r, using the exact floor.
No approximation of q by a real (non-integer) rank is made. -/
theorem eventually_tempo_log_gap (η : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℕ in atTop, tempoL (r : ℝ) - tempoL (tempoRankChoice η r : ℝ) ≤ a := by
  have hLogQ : Tendsto (fun r : ℕ => Real.log (tempoRankChoice η r : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp (tendsto_tempoRankChoice η)
  filter_upwards [eventually_tempoB_bounds η (max 4 (4/a)),
    eventually_ge_atTop (4 : ℕ), hLogQ.eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4/a))]
    with r hB hr hqlog hrBig
  let q := tempoRankChoice η r
  let B := tempoB η r
  have hB4 : 4 ≤ B := (le_max_left _ _).trans hB.1
  have hBK : 4/a ≤ B := (le_max_right _ _).trans hB.1
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hhalf : (r : ℝ)/2 ≤ (q : ℝ) := rankChoice_half hB4 hr
  have hq0 : 0 < (q : ℝ) := by linarith only [hhalf, hr0]
  have hb : (r : ℝ)/B ≤ (r : ℝ)-(q : ℝ) ∧
      (r : ℝ)-(q : ℝ) < (r : ℝ)/B+1 := floor_rank_bounds r hB1
  have hqr : (q : ℝ) ≤ (r : ℝ) := by
    linarith only [hb.1, div_nonneg hr0.le hB0.le]
  have hBa : (4 : ℝ) ≤ B*a := (div_le_iff₀ ha).1 hBK
  have hsmall : (r : ℝ)/B ≤ (r : ℝ)*a/4 := by
    apply (div_le_iff₀ hB0).2
    have H := mul_le_mul_of_nonneg_left hBa (show (0 : ℝ) ≤ (r : ℝ)/4 by positivity)
    nlinarith only [H]
  have hOne : (1 : ℝ) ≤ (r : ℝ)*a/4 := by
    have H := (div_le_iff₀ ha).1 hrBig
    linarith only [H]
  have hqscale := mul_le_mul_of_nonneg_right hhalf ha.le
  have hdiff : (r : ℝ)-(q : ℝ) ≤ a*(q : ℝ) := by
    nlinarith only [hb.2, hsmall, hOne, hqscale]
  exact (tempoL_gap hq0 hqr hqlog).2.trans ((div_le_iff₀ hq0).2 hdiff)

/-- The positive fixed gap B-C=η/2 pays for one unit of rounding. -/
theorem eventually_tempo_rounding_margin {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, 4 ≤ tempoB η r ∧ 0 < tempoC η r ∧
      tempoB η r * tempoC η r ≤ (r : ℝ)*(tempoB η r-tempoC η r) := by
  have hLogSq : Tendsto (fun r : ℕ => Real.log (r : ℝ)^2 / (r : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_tempoB_bounds η 4, eventually_logDenom_bounds (1-η) 4,
    (tendsto_order.1 hLogSq).2 (η/8) (by positivity), eventually_ge_atTop (4 : ℕ)]
    with r hB hC hSmall hr
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hC4 : 4 ≤ tempoC η r := hC.1
  have hC0 : 0 < tempoC η r := by linarith
  have hCupper : tempoC η r ≤ 2*Real.log (r : ℝ) := hC.2
  have hlog0 : 0 ≤ 2*Real.log (r : ℝ) := by linarith only [hB.1, hB.2]
  have hprod := mul_le_mul hB.2 hCupper hC0.le hlog0
  have hS := (div_lt_iff₀ hr0).1 hSmall
  have hdiff : tempoB η r-tempoC η r = η/2 := by unfold tempoB tempoC; ring
  refine ⟨hB.1, hC0, ?_⟩
  rw [hdiff]
  nlinarith only [hprod, hS]

/-- Tempo.tex (23) is an explicitly conditional input: for any natural
rank p that satisfies the equality with the given o(1) sequence, p≤r.
The rounding inequality holds even if no such witness p exists.
The positivity t₀>0 is not needed for this arithmetic implication; the
strict margin 4*t₀<η/2 is sufficient. -/
theorem eventually_tempo_rank_bridge {η t₀ : ℝ} (hη : 0 < η)
    (ht₀ : 4*t₀ < η/2) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ r : ℕ in atTop,
      let q := tempoRankChoice η r
      let D := tempoL (q : ℝ)-4*t₀+e q
      1 ≤ tempoB η r ∧ 0 < tempoC η r ∧ 0 < D ∧
        (∀ p : ℕ, (p : ℝ) = (q : ℝ)+(q : ℝ)/D → p ≤ r) ∧
        2*((r : ℝ)-(q : ℝ)) < 2*(r : ℝ)/tempoB η r+2 ∧
        2*(r : ℝ)/tempoB η r+2 ≤ 2*(r : ℝ)/tempoC η r := by
  let g : ℝ := η/2-4*t₀
  have hg : 0 < g := sub_pos.mpr ht₀
  have heq : Tendsto (fun r : ℕ => e (tempoRankChoice η r)) atTop (𝓝 0) :=
    he.comp (tendsto_tempoRankChoice η)
  filter_upwards [eventually_tempo_rounding_margin hη,
    eventually_tempo_log_gap η (show 0 < g/2 by positivity),
    (tendsto_order.1 heq).1 (-(g/2)) (by linarith)] with r hm hL hE
  dsimp only
  let q := tempoRankChoice η r
  let D := tempoL (q : ℝ)-4*t₀+e q
  have hB1 : 1 ≤ tempoB η r := by linarith only [hm.1]
  have hBD : tempoB η r ≤ D+1 := by
    dsimp only [g] at hL hE
    dsimp only [D, q, tempoB]
    linarith only [hL, hE]
  have hD : 0 < D := by linarith only [hm.1, hBD]
  have hround := absorb_floor_error (r := r) (q := q) hB1 hm.2.1 hm.2.2 rfl
  refine ⟨hB1, hm.2.1, hD, ?_, hround.1, hround.2⟩
  intro p hp
  exact rank_le_of_floor_eq (r := r) (q := q) hB1 hD hBD rfl hp

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.floor_rank_bounds
#print axioms Nuttall.DeficitII.rank_le_of_floor_eq
#print axioms Nuttall.DeficitII.absorb_floor_error
#print axioms Nuttall.DeficitII.tempoL_gap
#print axioms Nuttall.DeficitII.tendsto_tempoRankChoice
#print axioms Nuttall.DeficitII.eventually_tempo_log_gap
#print axioms Nuttall.DeficitII.eventually_tempo_rounding_margin
#print axioms Nuttall.DeficitII.eventually_tempo_rank_bridge
