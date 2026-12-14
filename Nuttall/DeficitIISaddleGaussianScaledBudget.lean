import Nuttall.DeficitIILiteralMassBudget

namespace Nuttall.DeficitII

noncomputable section

/-- An independent already-scaled Taylor error stays additive, instead of
being forced into the old constant-times-cubic input of C15. -/
theorem d98_gauss_budget_from_scaled_remainder
    (q : ℕ)
    (ε A B P U ρ : ℝ)
    (φ : ℂ → ℂ) (z κ : ℂ)
    (hq : 0 < q)
    (hA : 0 ≤ A)
    (hB : 0 < B)
    (hP : 0 ≤ P)
    (hU : 0 ≤ U)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hκ : 1/(2*B) ≤ κ.re)
    (hf : ‖z ^ (7/4 : ℂ)‖ ≤ P)
    (hAmp :
      ‖Complex.exp
        ((q : ℂ)*c13Action ε φ z)‖ ≤
          A*Real.sqrt (q : ℝ)) :
    c14GaussBudget q ε φ z κ
      (U*c13Scale (q : ℝ))
      ρ ≤
        ‖c12Normalizer‖ * A *
          ((3*U*c13Scale (q:ℝ)+2*P*ρ)*Real.sqrt (4*Real.pi*B) +
            P*(8*B*c13Scale (q:ℝ))*Real.sqrt (8*Real.pi*B)) := by

  let s := c13Scale (q : ℝ)
  let β := (q : ℂ)*κ/2
  let a := Complex.exp
    ((q : ℂ)*c13Action ε φ z)
  let f := z ^ (7/4 : ℂ)
  let J := c12LocalError f (U*s) ρ

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have hs : 0 < s :=
    c13_scale_pos hqR

  have hκ0 : 0 < κ.re :=
    (by positivity : 0 < 1/(2*B)).trans_le hκ

  have hβeq :
      β.re = (q : ℝ)*κ.re/2 := by
    dsimp [β]
    rw [show (2 : ℂ) =
      ((2 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_re]
    simp [Complex.mul_re]

  have hβ : 0 < β.re := by
    rw [hβeq]
    positivity

  have hκ' : 1 ≤ 2*B*κ.re := by
    have H :=
      (div_le_iff₀
        (show 0 < 2*B by positivity)).mp hκ
    nlinarith only [H]

  have hqβ :
      (q : ℝ) ≤ 4*B*β.re := by

    rw [hβeq]

    have H :=
      mul_le_mul_of_nonneg_left hκ' hqR.le

    nlinarith only [H]

  have hqβ₂ :
      (q : ℝ) ≤ 8*B*(β.re/2) := by
    convert hqβ using 1 <;> ring

  have hg₁ :=
    c15_gaussian_scaled
      (q : ℝ) β.re (4*B)
      hqR.le hβ hqβ

  have hg₂ :=
    c15_gaussian_scaled
      (q : ℝ) (β.re/2) (8*B)
      hqR.le (by positivity) hqβ₂

  have hG₁ :
      ‖a‖*Real.sqrt (Real.pi/β.re) ≤
        A*Real.sqrt (4*Real.pi*B) := by

    calc
      _ ≤ (A*Real.sqrt (q : ℝ)) *
          Real.sqrt (Real.pi/β.re) :=
        mul_le_mul_of_nonneg_right
          hAmp (Real.sqrt_nonneg _)
      _ = A*(Real.sqrt (q : ℝ) *
          Real.sqrt (Real.pi/β.re)) := by ring
      _ ≤ A*Real.sqrt (Real.pi*(4*B)) :=
        mul_le_mul_of_nonneg_left hg₁ hA
      _ = _ := by
        congr 1
        congr 1
        ring

  have hG₂ :
      ‖a‖*Real.sqrt (Real.pi/(β.re/2)) ≤
        A*Real.sqrt (8*Real.pi*B) := by

    calc
      _ ≤ (A*Real.sqrt (q : ℝ)) *
          Real.sqrt (Real.pi/(β.re/2)) :=
        mul_le_mul_of_nonneg_right
          hAmp (Real.sqrt_nonneg _)
      _ = A*(Real.sqrt (q : ℝ) *
          Real.sqrt (Real.pi/(β.re/2))) := by ring
      _ ≤ A*Real.sqrt (Real.pi*(8*B)) :=
        mul_le_mul_of_nonneg_left hg₂ hA
      _ = _ := by
        congr 1
        congr 1
        ring

  have htail :=
    c15_gaussian_tail_linear q β.re B
      hq hB hqβ

  have hJ0 : 0 ≤ J := by
    dsimp [J, c12LocalError]
    positivity

  have hJ :
      J ≤ 3*U*s+2*P*ρ := by

    unfold J c12LocalError
    calc
      _ = U*s + 2*ρ*‖f‖ + ρ*(2*(U*s)) := by ring
      _ ≤ U*s + 2*ρ*P + 1*(2*(U*s)) := by gcongr
      _ = _ := by ring

  change
    ‖c12Normalizer‖ * ‖a‖ *
      (J*Real.sqrt (Real.pi/β.re) +
        ‖f‖ *
          Real.exp
            (-β.re*(c13Width (q : ℝ))^2/2) *
          Real.sqrt (Real.pi/(β.re/2))) ≤ _

  calc
    _ = ‖c12Normalizer‖ *
      (J*(‖a‖*Real.sqrt (Real.pi/β.re)) +
        ‖f‖ *
          Real.exp
            (-β.re*(c13Width (q : ℝ))^2/2) *
          (‖a‖*Real.sqrt (Real.pi/(β.re/2)))) := by
      ring

    _ ≤ ‖c12Normalizer‖ *
      ((3*U*s+2*P*ρ) *
          (A*Real.sqrt (4*Real.pi*B)) +
        P*(8*B*s) *
          (A*Real.sqrt (8*Real.pi*B))) := by
      gcongr

    _ = ‖c12Normalizer‖ * A *
      ((3*U*s+2*P*ρ)*Real.sqrt (4*Real.pi*B) +
        P*(8*B*s)*Real.sqrt (8*Real.pi*B)) := by
      ring


end
end Nuttall.DeficitII
