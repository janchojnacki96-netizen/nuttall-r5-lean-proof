import Nuttall.DeficitIIFirstModeSector
import Nuttall.DeficitIMellinSaddleClearance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.PhysicalCutClearance
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- At fixed positive epsilon, the exact saddle
    equation makes u antitone in R. -/
private theorem saddle_u_antitone
    {C ε R₀ R₁ u₀ u₁ : ℝ}
    (he : 0 < ε)
    (hR₀ : 0 < R₀)
    (hR₁ : 0 < R₁)
    (hu₀ : 0 < u₀)
    (hord : R₀ ≤ R₁)
    (hsol₀ :
      2/R₀ = 1+ε*(Real.log u₀+1-C))
    (hsol₁ :
      2/R₁ = 1+ε*(Real.log u₁+1-C)) :
    u₁ ≤ u₀ := by

  have hrec : 2/R₁ ≤ 2/R₀ :=
    (div_le_div_iff₀ hR₁ hR₀).2
      (by linarith only [hord])

  by_contra! H

  have hlog := Real.log_lt_log hu₀ H
  have hmul := mul_lt_mul_of_pos_left hlog he

  rw [hsol₁, hsol₀] at hrec

  linarith only [hrec, hmul]

/-- Exact expression for lambda after eliminating h. -/
def saddleIndex (ε R u : ℝ) : ℝ :=
  2-2*u/R+ε*(R-u)

theorem saddleIndex_eq_of_physical
    {ε R u h lam : ℝ}
    (hR : 0 < R)
    (hs : R = u+h)
    (hl : lam = h*(2/R+ε)) :
    lam = saddleIndex ε R u := by

  have hh : h = R-u := by
    linarith only [hs]

  rw [hl, hh]
  unfold saddleIndex
  field_simp [hR.ne'] <;> ring

/-- Exact two-saddle difference, before imposing
    either ordering of R and u. -/
private theorem saddleIndex_diff
    {ε R₀ R₁ u₀ u₁ : ℝ}
    (hR₀ : 0 < R₀)
    (hR₁ : 0 < R₁) :
    saddleIndex ε R₁ u₁ -
        saddleIndex ε R₀ u₀ =
      2*(u₀-u₁)/R₀ +
      2*u₁*(R₁-R₀)/(R₀*R₁) +
      ε*((R₁-R₀)+(u₀-u₁)) := by

  unfold saddleIndex
  field_simp [hR₀.ne', hR₁.ne'] <;> ring

/-- Quantitative comparison of two exact saddles.

    Index 0 is the smaller rank, index 1 the
    larger rank. Neither endpoint a is assumed
    to have a positive real part. -/
theorem saddle_a_shift_bound
    {C ε R₀ R₁ u₀ u₁ a₀ a₁ lam₀ lam₁ : ℝ}
    (he : 0 < ε)
    (hR₀ : 0 < R₀)
    (hR₁ : 0 < R₁)
    (hR₀hi : R₀ ≤ 3)
    (hR₁hi : R₁ ≤ 3)
    (hu₀ : 0 < u₀)
    (hu₁ : 1/2 ≤ u₁)
    (hlam : lam₀ ≤ lam₁)
    (hsol₀ :
      2/R₀ = 1+ε*(Real.log u₀+1-C))
    (hsol₁ :
      2/R₁ = 1+ε*(Real.log u₁+1-C))
    (hidx₀ : lam₀ = saddleIndex ε R₀ u₀)
    (hidx₁ : lam₁ = saddleIndex ε R₁ u₁)
    (ha₀ : a₀ = 2*u₀-R₀)
    (ha₁ : a₁ = 2*u₁-R₁) :
    0 ≤ a₀-a₁ ∧
      a₀-a₁ ≤ 9*(lam₁-lam₀) := by

  have hu₁p : 0 < u₁ := by
    linarith only [hu₁]

  have hRord : R₀ ≤ R₁ := by
    by_contra! H

    have huRev :=
      saddle_u_antitone he hR₁ hR₀ hu₁p
        H.le hsol₁ hsol₀

    have hdiff :
        lam₀-lam₁ =
          2*(u₁-u₀)/R₁ +
          2*u₀*(R₀-R₁)/(R₁*R₀) +
          ε*((R₀-R₁)+(u₁-u₀)) := by
      rw [hidx₀, hidx₁]
      exact saddleIndex_diff hR₁ hR₀

    have hN₁ :
        0 ≤ 2*(u₁-u₀)/R₁ :=
      div_nonneg
        (mul_nonneg
          (by norm_num) (sub_nonneg.mpr huRev))
        hR₁.le

    have hP :
        0 < 2*u₀*(R₀-R₁)/(R₁*R₀) :=
      div_pos
        (mul_pos
          (mul_pos (by norm_num) hu₀)
          (sub_pos.mpr H))
        (mul_pos hR₁ hR₀)

    have hN₂ :
        0 ≤ ε*((R₀-R₁)+(u₁-u₀)) :=
      mul_nonneg he.le
        (add_nonneg
          (sub_nonneg.mpr H.le)
          (sub_nonneg.mpr huRev))

    linarith only [hdiff, hN₁, hP, hN₂, hlam]

  have huord :=
    saddle_u_antitone he hR₀ hR₁ hu₀
      hRord hsol₀ hsol₁

  have hDu : 0 ≤ u₀-u₁ :=
    sub_nonneg.mpr huord

  have hDR : 0 ≤ R₁-R₀ :=
    sub_nonneg.mpr hRord

  have hdiff :
      lam₁-lam₀ =
        2*(u₀-u₁)/R₀ +
        2*u₁*(R₁-R₀)/(R₀*R₁) +
        ε*((R₁-R₀)+(u₀-u₁)) := by
    rw [hidx₁, hidx₀]
    exact saddleIndex_diff hR₀ hR₁

  have hUterm :
      (2/3:ℝ)*(u₀-u₁) ≤
        2*(u₀-u₁)/R₀ := by

    calc
      _ = 2*(u₀-u₁)/3 := by ring
      _ ≤ _ :=
        div_le_div_of_nonneg_left
          (mul_nonneg (by norm_num) hDu)
          hR₀ hR₀hi

  have hRR : R₀*R₁ ≤ 9 := by
    calc
      R₀*R₁ ≤ (3:ℝ)*3 :=
        mul_le_mul hR₀hi hR₁hi
          hR₁.le (by norm_num)
      _ = 9 := by norm_num

  have hRterm :
      (R₁-R₀)/9 ≤
        2*u₁*(R₁-R₀)/(R₀*R₁) := by

    calc
      _ ≤ (R₁-R₀)/(R₀*R₁) :=
        div_le_div_of_nonneg_left
          hDR (mul_pos hR₀ hR₁) hRR
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right
          _ (mul_pos hR₀ hR₁).le

        nlinarith only
          [mul_nonneg
            (show 0 ≤ 2*u₁-1 by linarith)
            hDR]

  have hN :
      0 ≤ ε*((R₁-R₀)+(u₀-u₁)) :=
    mul_nonneg he.le (add_nonneg hDR hDu)

  have hbudget :
      (2/3:ℝ)*(u₀-u₁)+(R₁-R₀)/9 ≤
        lam₁-lam₀ := by
    rw [hdiff]
    linarith only [hUterm, hRterm, hN]

  constructor
  · linarith only [ha₀, ha₁, hDu, hDR]
  · linarith only [ha₀, ha₁, hbudget, hDu]

/-- The adjacent integer ranks use exactly
    the same Mellin parameter q. -/
theorem adjacent_rank_lambda_difference
    {p q : ℕ}
    (hp : 1 ≤ p) :
    (p:ℝ)/(q:ℝ) -
      ((p-1:ℕ):ℝ)/(q:ℝ) =
        1/(q:ℝ) := by

  rw [Nat.cast_sub hp, Nat.cast_one]
  ring

/-- The one-unit enlargement of the cubic band
    simultaneously covers p and p-1. -/
theorem adjacent_rank_cubic_band
    {p q : ℕ} {a₀ a₁ ε C₁ : ℝ}
    (hp : 2 ≤ p)
    (hq : 0 < q)
    (he : 0 < ε)
    (hbuffer : 9 ≤ (q:ℝ)*ε^3)
    (hshift :
      0 ≤ a₀-a₁ ∧
      a₀-a₁ ≤
        9*((p:ℝ)/(q:ℝ) -
          ((p-1:ℕ):ℝ)/(q:ℝ)))
    (hband : |a₁| ≤ C₁*ε^3) :
    |a₁| ≤ (C₁+1)*ε^3 ∧
      |a₀| ≤ (C₁+1)*ε^3 := by

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hstep :=
    adjacent_rank_lambda_difference
      (p := p) (q := q)
      (by omega)

  have hsmall : 9/(q:ℝ) ≤ ε^3 := by
    apply (div_le_iff₀ hqR).2
    simpa only [mul_comm] using hbuffer

  have hmove : a₀-a₁ ≤ ε^3 := by
    calc
      _ ≤
        9*((p:ℝ)/(q:ℝ) -
          ((p-1:ℕ):ℝ)/(q:ℝ)) := hshift.2
      _ = 9/(q:ℝ) := by rw [hstep]; ring
      _ ≤ _ := hsmall

  have hb := abs_le.mp hband
  have he3 : 0 ≤ ε^3 := by positivity

  constructor
  · nlinarith only [hband, he3]
  · apply abs_le.mpr
    constructor
    · nlinarith only [hb.1, hshift.1, he3]
    · nlinarith only [hb.2, hmove]

/-- Uniform cubic Mellin buffer on the entire
    X >= pi range. In particular it holds at
    every t in the tuning interval. -/
theorem eventually_mellin_cubic_buffer
    (K : ℝ) (hK : 0 < K) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) {X : ℝ}
        (hX : 0 < X),
        Real.pi ≤ X →
        K ≤ (q:ℝ)*
          ((mellinW q X hq hX)⁻¹)^3 := by

  have hL :
      Tendsto
        (fun q : ℕ => Real.log (q:ℝ))
        atTop atTop :=
    Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop

  have hLq :
      Tendsto
        (fun q : ℕ =>
          Real.log (q:ℝ)^3/(q:ℝ))
        atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop
      (n := 3)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop

  obtain ⟨Q, _, hQ⟩ :=
    mellinW_inv_mul_log_eventually
      (κ := (1/2:ℝ)) (by norm_num)

  have hsmallPos : 0 < 1/(8*K) :=
    by positivity

  filter_upwards
    [eventually_ge_atTop Q,
     hL.eventually
       (eventually_gt_atTop (0:ℝ)),
     (tendsto_order.1 hLq).2
       (1/(8*K)) hsmallPos]
    with q hRank hl hsmall

  intro hq X hX hπ

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  let ε : ℝ := (mellinW q X hq hX)⁻¹
  let L : ℝ := Real.log (q:ℝ)

  have hεL : (1/2:ℝ) ≤ ε*L :=
    hQ q hRank hq hX hπ

  have hpw :
      (1/2:ℝ)^3 ≤ (ε*L)^3 :=
    pow_le_pow_left₀
      (by norm_num) hεL 3

  rw [mul_pow] at hpw

  have hpowQ :=
    mul_le_mul_of_nonneg_left hpw hqR.le

  change L^3/(q:ℝ) < 1/(8*K) at hsmall

  have hcross :=
    (div_lt_div_iff₀ hqR
      (show 0 < 8*K by positivity)).mp
      hsmall

  have hKL : K*L^3 ≤ (q:ℝ)/8 := by
    nlinarith only [hcross]

  have hcompare :
      K*L^3 ≤ ((q:ℝ)*ε^3)*L^3 := by
    calc
      _ ≤ (q:ℝ)/8 := hKL
      _ = (q:ℝ)*(1/2:ℝ)^3 := by ring
      _ ≤ (q:ℝ)*(ε^3*L^3) := hpowQ
      _ = _ := by ring

  change K ≤ (q:ℝ)*ε^3

  by_contra! hbad
  exact (not_lt_of_ge hcompare) (mul_lt_mul_of_pos_right hbad (pow_pos hl 3))

/-- Both distinct physical cuts use the same
    logarithm domain, d and radius epsilon^8.

    The geometric receipts are explicit.
    No determinant nonvanishing is assumed. -/
theorem adjacent_firstMode_tubes
    {K₀ K₁ : Set ℂ}
    {d ε a₀ a₁ C₁ M δ₀ δ Kmax : ℝ}
    (G₀ : PhysicalCutGeometry a₀ δ₀ Kmax K₀)
    (G₁ : PhysicalCutGeometry a₁ δ₀ Kmax K₁)
    (hd : 0 < d)
    (he : 0 < ε)
    (hM : 0 < M)
    (ha₀ : |a₀| ≤ (C₁+1)*ε^3)
    (ha₁ : |a₁| ≤ (C₁+1)*ε^3)
    (hnorm : δ ≤ δ₀-M*ε^8)
    (hroom :
      2*((C₁+1)*ε^3+M*ε^8) ≤ δ)
    (hlarge : 144 ≤ d*δ) :
    (K₀ ⊆ physicalCutTube K₀ (M*ε^8) ∧
      physicalCutTube K₀ (M*ε^8) ⊆
        firstModeLogDomain d) ∧
    (K₁ ⊆ physicalCutTube K₁ (M*ε^8) ∧
      physicalCutTube K₁ (M*ε^8) ⊆
        firstModeLogDomain d) := by

  exact
    ⟨firstModeLogDomain_on_cubic_tube
        G₀ hd he hM ha₀ hnorm hroom hlarge,
     firstModeLogDomain_on_cubic_tube
        G₁ hd he hM ha₁ hnorm hroom hlarge⟩

end
end Nuttall.DeficitII
