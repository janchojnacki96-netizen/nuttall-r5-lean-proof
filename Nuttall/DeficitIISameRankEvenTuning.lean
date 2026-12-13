import Nuttall.DeficitIIPhaseTuning
import Nuttall.DeficitIIFivePhaseConstants
import Nuttall.DeficitIIPhaseDerivative20
import Nuttall.DeficitIISaddlePrefactorLiteral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set

noncomputable section

local notation "B" => (2*Real.log 2)

/-- Even tuning at the SAME rank, center and
logarithm as D58.

Only the phase part of the D58 derivative
receipt is needed. No quotient assumptions. -/
theorem d59_same_rank_even_tuning
    (q e₀ lam ec d C Nθ : ℝ)
    (A P L : TempoParam → ℂ)
    (n : ℤ)
    (hq : 0 < q)
    (he₀ : 0 < e₀)
    (he₀1 : e₀ ≤ 1)
    (hscale : 1 ≤ q*e₀^3)
    (hd : 0 ≤ d)
    (hdB : d < B)
    (hC : 0 ≤ C)
    (hNθ : 0 ≤ Nθ) :

    let ρ := (B-d)/(4*B)
    let κ := (1-ρ)*(2*B)

    let θ (t : ℝ) :=
      tempoUnwrappedPhase q
        (A (t,lam)) (L (t,lam))

    let odd := (2*(n:ℝ)+1)*Real.pi

    (2*C+Nθ)*e₀ ≤ ρ*(2*B) →

    |odd-θ ec| ≤ d →

    (∀ t ∈ Icc (ec-10/q) (ec+10/q),

      t ≤ 2*e₀ ∧

      HasDerivAt θ (deriv θ t) t ∧

      |deriv θ t+2*B*q|
        ≤ C*q*t+Nθ) →

    (∀ t ∈ Icc (ec-10/q) (ec+10/q),

      Complex.exp (L (t,lam)) =
        P (t,lam)) →

    ∃ (k : ℤ) (ep : ℝ),

      (k = n ∨ k = n+1) ∧

      ep ∈ Icc (ec-10/q) (ec+10/q) ∧

      θ ep = 2*(k:ℝ)*Real.pi ∧

      |ep-ec| ≤ Real.pi/(κ*q) ∧

      Real.cos (θ ep) = 1 ∧

      Complex.exp (L (ep,lam)) =
        P (ep,lam) := by

  intro ρ κ θ odd hSmall hOdd hLocal hExp

  have hB : 0 < B :=
    mul_pos (by norm_num)
      (Real.log_pos (by norm_num))

  have hρ4 : ρ ≤ 1/4 := by
    dsimp [ρ]

    apply (div_le_iff₀
      (show 0 < 4*B by positivity)).mpr

    nlinarith only [hd]

  have hκB : B ≤ κ := by

    have J :=
      mul_le_mul_of_nonneg_left
        hρ4 hB.le

    dsimp [κ]

    nlinarith only [J,hB.le]

  have hκ : 0 < κ :=
    hB.trans_le hκB

  have hπ := Real.pi_pos

  have hGap₁ : 0 < 3*B-Real.pi :=
    fivePhase_gap_and_order.1

  have hGap₂ : 3*B-Real.pi < B :=
    fivePhase_gap_and_order.2.1

  have hdπ : d ≤ Real.pi := by
    linarith only [hdB,hGap₂,hB]

  have hWindow : Real.pi ≤ 10*κ := by
    linarith only [hGap₁,hκB,hB]

  -- Existing Lambert scale, weakened to q*e₀.
  have he3 : e₀^3 ≤ e₀ := by

    have J : e₀^2 ≤ 1 := by
      simpa using
        pow_le_pow_left₀ he₀.le he₀1 2

    calc
      _ = e₀^2*e₀ := by ring
      _ ≤ 1*e₀ :=
        mul_le_mul_of_nonneg_right
          J he₀.le
      _ = _ := one_mul _

  have hq₁ : 1 ≤ q*e₀ :=
    hscale.trans
      (mul_le_mul_of_nonneg_left
        he3 hq.le)

  -- Recover the SAME derivative margin as D58.
  have hdown :
      ∀ t ∈ Ioo (ec-10/q) (ec+10/q),

        deriv θ t ≤ -(κ*q) := by

    intro t ht

    obtain ⟨htUpper,_,hErr⟩ :=
      hLocal t (Ioo_subset_Icc_self ht)

    have J :=
      mul_le_mul_of_nonneg_left
        htUpper
        (mul_nonneg hC hq.le)

    have JN :=
      mul_le_mul_of_nonneg_left
        hq₁ hNθ

    have JS :=
      mul_le_mul_of_nonneg_right
        hSmall hq.le

    have hrel :
        |deriv θ t+2*B*q|
          ≤ ρ*(2*B*q) := by

      nlinarith only [hErr,J,JN,JS]

    dsimp only [κ]

    nlinarith only [(abs_le.mp hrel).2]

  have hcont :
      ContinuousOn θ
        (Icc (ec-10/q) (ec+10/q)) := by

    intro t ht

    exact
      ((hLocal t ht).2.1.continuousAt)
        .continuousWithinAt

  have hderiv :
      ∀ t ∈ Ioo (ec-10/q) (ec+10/q),
        HasDerivAt θ (deriv θ t) t :=
    fun t ht =>
      (hLocal t (Ioo_subset_Icc_self ht)).2.1

  -- A14/D5's existing adjacent even target.
  let k : ℤ :=
    if θ ec ≤ odd then n else n+1

  have hk : k = n ∨ k = n+1 := by
    by_cases h : θ ec ≤ odd

    · exact Or.inl (by simp [k,h])
    · exact Or.inr (by simp [k,h])

  have hOddπ : |odd-θ ec| ≤ Real.pi :=
    hOdd.trans hdπ

  have hEven :
      |2*(k:ℝ)*Real.pi-θ ec|
        ≤ Real.pi := by

    obtain ⟨hlo,hhi⟩ :=
      abs_le.mp hOddπ

    by_cases h : θ ec ≤ odd

    · have heq :
          2*(k:ℝ)*Real.pi =
            odd-Real.pi := by

        simp [k,h,odd] <;> ring

      rw [heq]

      exact abs_le.mpr
        ⟨by linarith only [h],
         by linarith only [hhi,hπ]⟩

    · have heq :
          2*(k:ℝ)*Real.pi =
            odd+Real.pi := by

        simp [k,h,odd,Int.cast_add] <;> ring

      rw [heq]

      have hlt : odd < θ ec :=
        lt_of_not_ge h

      exact abs_le.mpr
        ⟨by linarith only [hlo,hπ],
         by linarith only [hlt]⟩

  -- Reuse D3 at the exact same physical rank.
  obtain ⟨ep,hep,hPhase,hDist⟩ :=
    phaseTuning_hit_window
      θ (deriv θ) ec q κ
      (2*(k:ℝ)*Real.pi)
      hq hκ hcont hderiv
      (Or.inr hdown)
      (hEven.trans hWindow)

  have hDistπ :
      |ep-ec| ≤ Real.pi/(κ*q) :=
    hDist.trans
      (div_le_div_of_nonneg_right
        hEven (mul_nonneg hκ.le hq.le))

  have hCos : Real.cos (θ ep) = 1 := by

    rw [hPhase,
      show 2*(k:ℝ)*Real.pi =
        (k:ℝ)*(2*Real.pi) by ring,
      Real.cos_int_mul_two_pi]

  exact ⟨k,ep,hk,hep,hPhase,hDistπ,
    hCos,hExp ep hep⟩

end
end Nuttall.DeficitII
