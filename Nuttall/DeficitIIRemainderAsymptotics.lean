import Nuttall.DeficitIIKernelReplacement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Nuttall.DeficitII

open Filter Asymptotics
open scoped Topology

noncomputable section

/-- Collapse every contribution, including the
all-orders tail, to one polynomial envelope. -/
theorem c11_error_le
    (C L δ W R η θ P s : ℝ)
    (hP : 1 ≤ P)
    (hs : 0 ≤ s)
    (hs1 : s ≤ 1)
    (hC : 0 ≤ C)
    (hL : 0 ≤ L)
    (hδ : 0 ≤ δ)
    (hW : 0 ≤ W)
    (hR : 0 ≤ R)
    (hη : 0 ≤ η)
    (hθ : 0 ≤ θ)
    (hCP : C ≤ P)
    (hLP : L ≤ P)
    (hWP : W ≤ P)
    (hδs : δ ≤ s)
    (hRs : R ≤ P * s)
    (hηs : η ≤ P * s)
    (hθs : θ ≤ P * s) :
    c11Error C L δ W R η θ ≤
      52 * P ^ 6 * s := by

  have hP0 : 0 ≤ P :=
    zero_le_one.trans hP

  have hηP : η ≤ P :=
    hηs.trans
      (mul_le_of_le_one_right hP0 hs1)

  have hT : W + η ≤ 2 * P := by
    linarith

  have hT' : 2 * W + η ≤ 3 * P := by
    linarith

  have hp2 : P ^ 2 ≤ P ^ 6 :=
    pow_le_pow_right₀ hP (by norm_num)

  have hp4 : P ^ 4 ≤ P ^ 6 :=
    pow_le_pow_right₀ hP (by norm_num)

  calc
    _ ≤
      ((2 * P * s * P + P * (P * s)) +
       (3 * P * P * s * P ^ 2 +
        2 * P ^ 2 * P * (P * s)) +
       2 * (2 * P * P) ^ 3 * s) +
      2 * P * (P * s) +
      2 * P ^ 2 * (P * s) * (3 * P) +
      (2 * (2 * P) * (P * s) +
       4 * P * (P * s) * (2 * P) ^ 2) := by
      unfold c11Error c9Error
      gcongr
    _ = (9 * P ^ 2 + 27 * P ^ 4 +
          16 * P ^ 6) * s := by ring
    _ ≤ (9 * P ^ 6 + 27 * P ^ 6 +
          16 * P ^ 6) * s := by
      gcongr
    _ = _ := by ring

def c11Scale (q : ℝ) : ℝ :=
  q ^ (-(1 / 5 : ℝ))

def c11Envelope
    (A : ℝ) (N : ℕ) (q : ℝ) : ℝ :=
  A * (Real.log q) ^ N

/-- The upper amplitude bound in (14) is sufficient
to control the total mass, provided the preceding
contour mass estimate is supplied.

The lower amplitude bound is not needed here. -/
theorem c11_mass_from14
    (q ε amp B D W : ℝ)
    (hq : 0 < q)
    (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (hB : 0 ≤ B)
    (hD : 0 ≤ D)
    (h14 :
      amp ≤ B * Real.sqrt q *
        ε ^ (3 / 2 : ℝ))
    (hmass :
      W ≤ D * (1 + amp / Real.sqrt q)) :
    W ≤ D * (1 + B) := by

  have hsqrt : 0 < Real.sqrt q :=
    Real.sqrt_pos.2 hq

  have hpow : ε ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one hε hε1 (by norm_num)

  have hamp : amp / Real.sqrt q ≤ B := by
    apply (div_le_iff₀ hsqrt).mpr
    exact h14.trans
      (mul_le_of_le_one_right
        (mul_nonneg hB hsqrt.le) hpow)

  exact hmass.trans
    (mul_le_mul_of_nonneg_left
      (by linarith only [hamp]) hD)

/-- Uniform small-o lemma for a logarithmic envelope.

The filter may include all tuning parameters,
not just a single sequence of q. -/
theorem c11_log_envelope_littleO
    {ι : Type*}
    (l : Filter ι)
    (q ε0 : ι → ℝ)
    (e : ι → ℂ)
    (A c : ℝ)
    (N : ℕ)
    (hA : 0 < A)
    (hc : 0 < c)
    (hq : Tendsto q l atTop)
    (hε0 :
      ∀ᶠ i in l,
        c ≤ ε0 i * Real.log (q i))
    (hbound :
      ∀ᶠ i in l,
        ‖e i‖ ≤
          52 * (c11Envelope A N (q i)) ^ 6 *
            c11Scale (q i)) :
    e =o[l] (fun i => ε0 i ^ 2) := by

  have hlog :
      (fun i =>
        (Real.log (q i)) ^ (N * 6 + 2))
      =o[l]
      (fun i => (q i) ^ (1 / 5 : ℝ)) := by
    simpa only [Real.rpow_natCast, Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop
        ((N * 6 + 2 : ℕ) : ℝ)
        (by norm_num : (0 : ℝ) < 1 / 5)
      ).comp_tendsto hq

  apply Asymptotics.isLittleO_iff.mpr
  intro r hr

  let γ : ℝ := r * c ^ 2 / (52 * A ^ 6)

  have hγ : 0 < γ := by
    dsimp [γ]
    positivity

  filter_upwards
    [hlog.bound hγ, hbound, hε0,
      hq.eventually_ge_atTop (2 : ℝ)]
    with i hi hb he hqi

  have hq0 : 0 < q i := by linarith

  have hl : 0 < Real.log (q i) :=
    Real.log_pos (by linarith)

  have hspos :
      0 < (q i) ^ (1 / 5 : ℝ) :=
    Real.rpow_pos_of_pos hq0 _

  have hlb :
      (Real.log (q i)) ^ (N * 6 + 2) ≤
        γ * (q i) ^ (1 / 5 : ℝ) := by
    simpa only [
      Real.norm_eq_abs,
      abs_of_nonneg
        (pow_nonneg hl.le (N * 6 + 2)),
      abs_of_nonneg hspos.le
    ] using hi

  have hquot :
      (Real.log (q i)) ^ (N * 6 + 2) /
        (q i) ^ (1 / 5 : ℝ) ≤ γ :=
    (div_le_iff₀ hspos).mpr hlb

  have hm :
      ‖e i‖ * (Real.log (q i)) ^ 2 ≤
        r * c ^ 2 := by
    calc
      _ ≤
        (52 * (c11Envelope A N (q i)) ^ 6 *
          c11Scale (q i)) *
            (Real.log (q i)) ^ 2 :=
        mul_le_mul_of_nonneg_right hb
          (sq_nonneg _)
      _ =
        (52 * A ^ 6) *
          ((Real.log (q i)) ^ (N * 6 + 2) /
            (q i) ^ (1 / 5 : ℝ)) := by
        unfold c11Envelope c11Scale
        rw [Real.rpow_neg hq0.le,
          mul_pow, ← pow_mul,
          pow_add, div_eq_mul_inv]
        ring
      _ ≤ (52 * A ^ 6) * γ :=
        mul_le_mul_of_nonneg_left
          hquot (by positivity)
      _ = _ := by
        dsimp [γ]
        field_simp [hA.ne'] <;> ring

  have hsq :
      c ^ 2 ≤
        (ε0 i * Real.log (q i)) ^ 2 :=
    pow_le_pow_left₀ hc.le he 2

  have hm' :
      ‖e i‖ * (Real.log (q i)) ^ 2 ≤
        (r * ε0 i ^ 2) *
          (Real.log (q i)) ^ 2 := by
    calc
      _ ≤ r * c ^ 2 := hm
      _ ≤ r * (ε0 i * Real.log (q i)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hr.le
      _ = _ := by ring

  have H :=
    le_of_mul_le_mul_right hm' (pow_pos hl 2)

  simpa only [
    Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (ε0 i))
  ] using H


theorem c11_uniform_remainder
    {ι : Type*}
    (l : Filter ι)
    (q ε0 : ι → ℝ)
    (A0 c : ℝ)
    (N : ℕ)
    (hA0 : 0 < A0)
    (hc : 0 < c)
    (hq : Tendsto q l atTop)
    (hε0 :
      ∀ᶠ i in l,
        c ≤ ε0 i * Real.log (q i))
    (Q Ap Am mp mm : ι → ℂ)
    (Kq Kstar :
      ι → Matrix (Fin 2) (Fin 2) ℂ)
    (C L δ W R η θ : ι → ℝ)

    -- Global physical envelopes.
    (hphysical :
      ∀ᶠ i in l,
        1 ≤ c11Envelope A0 N (q i) ∧
        0 ≤ L i ∧
        C i ≤ c11Envelope A0 N (q i) ∧
        L i ≤ c11Envelope A0 N (q i) ∧
        W i ≤ c11Envelope A0 N (q i) ∧
        0 ≤ R i ∧
        δ i = (c11Scale (q i)) ^ 2 ∧
        R i ≤ δ i * W i)

    -- Equation (6) and the D -> D₀ replacement.
    (hkernel :
      ∀ᶠ i in l,
        (∀ a b, ‖Kq i a b‖ ≤ C i) ∧
        (∀ a b, ‖Kstar i a b‖ ≤ C i) ∧
        (∀ a b,
          ‖Kq i a b - Kstar i a b‖ ≤ θ i) ∧
        θ i ≤
          c11Envelope A0 N (q i) *
            (c11Scale (q i)) ^ 5)

    -- Actual window masses.
    (hmass :
      ∀ᶠ i in l,
        ‖Ap i‖ ≤ W i ∧
        ‖Am i‖ ≤ W i)

    -- Independent, still analytic input (15).
    (h15 :
      ∀ᶠ i in l,
        ‖Ap i - mp i‖ ≤ η i ∧
        ‖Am i - mm i‖ ≤ η i ∧
        η i ≤
          c11Envelope A0 N (q i) *
            c11Scale (q i))

    -- The complete C9 result before mass replacement.
    (h16 :
      ∀ᶠ i in l,
        ‖Q i -
          c11Saddle (Ap i) (Am i) (Kq i)‖ ≤
          c9Error
            (C i) (L i) (δ i) (W i) (R i))

    -- Exact algebraic identity from C10.
    (F : ι → ℂ)
    (hmodel :
      ∀ᶠ i in l,
        c11Saddle (mp i) (mm i) (Kstar i) =
          F i) :
    (fun i => Q i - F i)
      =o[l] (fun i => ε0 i ^ 2) := by

  apply c11_log_envelope_littleO
    l q ε0 (fun i => Q i - F i)
    A0 c N hA0 hc hq hε0

  filter_upwards
    [hq.eventually_ge_atTop (2 : ℝ),
      hphysical, hkernel, hmass,
      h15, h16, hmodel]
    with i hqi hp hk hm h15i h16i hmodeli

  rcases hp with
    ⟨hP, hL0, hCP, hLP, hWP,
      hR0, hδ, hR⟩

  rcases hk with
    ⟨hKq, hKstar, hdiff, hθrate⟩

  rcases hm with ⟨hAp, hAm⟩
  rcases h15i with ⟨h15p, h15m, hηrate⟩

  let P := c11Envelope A0 N (q i)
  let s := c11Scale (q i)

  have hP0 : 0 ≤ P :=
    zero_le_one.trans hP

  have hs0 : 0 ≤ s :=
    Real.rpow_nonneg (by linarith) _

  have hs1 : s ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith) (by norm_num)

  have hs2 : s ^ 2 ≤ s := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one
        hs0 hs1 (by norm_num : 1 ≤ (2 : ℕ))

  have hs5 : s ^ 5 ≤ s := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one
        hs0 hs1 (by norm_num : 1 ≤ (5 : ℕ))

  have hC0 : 0 ≤ C i :=
    (norm_nonneg _).trans (hKq 0 0)

  have hW0 : 0 ≤ W i :=
    (norm_nonneg _).trans hAp

  have hη0 : 0 ≤ η i :=
    (norm_nonneg _).trans h15p

  have hθ0 : 0 ≤ θ i :=
    (norm_nonneg _).trans (hdiff 0 0)

  have hδ0 : 0 ≤ δ i := by
    rw [hδ]
    exact sq_nonneg _

  have hδs : δ i ≤ s := by
    rw [hδ]
    exact hs2

  have hRs : R i ≤ P * s := by
    calc
      _ ≤ δ i * W i := hR
      _ ≤ s * P :=
        mul_le_mul hδs hWP hW0 hs0
      _ = _ := mul_comm _ _

  have hθs : θ i ≤ P * s :=
    hθrate.trans
      (mul_le_mul_of_nonneg_left hs5 hP0)

  have H :=
    c11_replace_all
      (Q i) (Ap i) (Am i) (mp i) (mm i)
      (Kq i) (Kstar i)
      (C i) (L i) (δ i) (W i)
      (R i) (η i) (θ i)
      hC0 hW0 hη0 hθ0
      hAp hAm h15p h15m
      hKq hKstar hdiff h16i

  rw [hmodeli] at H

  exact H.trans
    (c11_error_le
      (C i) (L i) (δ i) (W i)
      (R i) (η i) (θ i) P s
      hP hs0 hs1
      hC0 hL0 hδ0 hW0 hR0 hη0 hθ0
      hCP hLP hWP hδs hRs hηrate hθs)

end

end Nuttall.DeficitII
