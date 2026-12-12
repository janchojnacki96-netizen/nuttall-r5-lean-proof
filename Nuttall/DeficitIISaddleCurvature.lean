import Nuttall.DeficitIISaddleLocalBranch
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex

noncomputable section

/-- Transfer the D10-D11 center estimates
to the actual saddle. -/
theorem tempoSaddle_multiplier_at_saddle
    {h h0 z : ℂ}
    {e K M C D : ℝ}
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hK : 0 ≤ K)
    (hM : 0 ≤ M)
    (hz : ‖z‖ ≤ K * e)
    (hlocal : ‖h - h0‖ ≤ M * ‖z‖ ^ 2)
    (hcenter : ‖h0 - 1‖ ≤ C * e)
    (him : |h0.im - e| ≤ D * e ^ 2) :
    ‖h - 1‖ ≤ (C + M * K ^ 2) * e ∧
    |h.im - e| ≤ (D + M * K ^ 2) * e ^ 2 := by

  have hz2 :=
    pow_le_pow_left₀ (norm_nonneg z) hz 2

  have hdiff :
      ‖h - h0‖ ≤ M * K ^ 2 * e ^ 2 := by
    calc
      _ ≤ M * (K * e) ^ 2 :=
        hlocal.trans
          (mul_le_mul_of_nonneg_left hz2 hM)
      _ = _ := by ring

  have he2 : e ^ 2 ≤ e := by
    nlinarith only
      [mul_nonneg he (sub_nonneg.mpr he1)]

  have hdiff' :
      ‖h - h0‖ ≤ M * K ^ 2 * e :=
    hdiff.trans
      (mul_le_mul_of_nonneg_left he2
        (by positivity))

  constructor

  · calc
      ‖h - 1‖ =
          ‖(h - h0) + (h0 - 1)‖ := by
        congr 1 <;> ring
      _ ≤ ‖h - h0‖ + ‖h0 - 1‖ :=
        norm_add_le _ _
      _ ≤ M * K ^ 2 * e + C * e :=
        add_le_add hdiff' hcenter
      _ = _ := by ring

  · have hh :=
      (Complex.abs_im_le_norm (h - h0)).trans hdiff

    rw [show h.im - e =
      (h - h0).im + (h0.im - e) by
        rw [Complex.sub_im]
        ring]

    calc
      _ ≤ |(h - h0).im| + |h0.im - e| :=
        abs_add_le _ _
      _ ≤ M * K ^ 2 * e ^ 2 + D * e ^ 2 :=
        add_le_add hh him
      _ = _ := by ring

/-- Exact scaled curvature obtained from the
stationary equation and the local derivative
formula established in D13. -/
theorem tempoSaddle_curvature_scaled
    {h d z Q : ℂ} {B e : ℝ}
    (hz : z ≠ 0)
    (hstation : z * h = ((B * e : ℝ) : ℂ))
    (hQ : Q = (h + 2 * z ^ 2 * d) /
      (2 * Complex.I * z)) :
    2 * Complex.I * ((B * e : ℝ) : ℂ) * Q =
      h ^ 2 + 2 * z ^ 2 * h * d := by

  rw [← hstation, hQ]
  field_simp [hz, Complex.I_ne_zero] <;> ring

/-- Both the complex scaled curvature estimate
and its sharper imaginary-component estimate. -/
theorem tempoSaddle_curvature_errors
    {h d z Q : ℂ}
    {B e K M U V : ℝ}
    (he : 0 ≤ e)
    (hK : 0 ≤ K)
    (hM : 0 ≤ M)
    (hU : 0 ≤ U)
    (hV : 0 ≤ V)
    (hsmall : U * e ≤ 1)
    (hz : ‖z‖ ≤ K * e)
    (hd : ‖d‖ ≤ M)
    (hh : ‖h - 1‖ ≤ U * e)
    (him : |h.im - e| ≤ V * e ^ 2)
    (hscaled :
      2 * Complex.I * ((B * e : ℝ) : ℂ) * Q =
        h ^ 2 + 2 * z ^ 2 * h * d) :
    ‖2 * Complex.I * ((B * e : ℝ) : ℂ) * Q - 1‖
      ≤ 2 * U * e + (U ^ 2 + 4 * K ^ 2 * M) * e ^ 2 ∧
    |2 * B * e * Q.re - 2 * e|
      ≤ (2 * V + U ^ 2 + 4 * K ^ 2 * M) * e ^ 2 := by

  let N : ℂ :=
    2 * Complex.I * ((B * e : ℝ) : ℂ) * Q

  let R : ℂ :=
    (h - 1) ^ 2 + 2 * z ^ 2 * h * d

  have hh2 : ‖h‖ ≤ 2 := by
    have H := norm_add_le (h - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at H
    linarith only [H, hh, hsmall]

  have hz2 :=
    pow_le_pow_left₀ (norm_nonneg z) hz 2

  have hsq :
      ‖(h - 1) ^ 2‖ ≤ (U * e) ^ 2 := by
    rw [Complex.norm_pow]
    exact pow_le_pow_left₀
      (norm_nonneg _) hh 2

  have hp :
      ‖2 * z ^ 2 * h * d‖ ≤
        4 * K ^ 2 * M * e ^ 2 := by
    calc
      _ = 2 * ‖z‖ ^ 2 * ‖h‖ * ‖d‖ := by
        simp [Complex.norm_mul, Complex.norm_pow]
      _ ≤ 2 * (K * e) ^ 2 * 2 * M := by
        gcongr
      _ = _ := by ring

  have hR :
      ‖R‖ ≤ (U ^ 2 + 4 * K ^ 2 * M) * e ^ 2 := by
    calc
      _ ≤ ‖(h - 1) ^ 2‖ + ‖2 * z ^ 2 * h * d‖ :=
        norm_add_le _ _
      _ ≤ (U * e) ^ 2 + 4 * K ^ 2 * M * e ^ 2 :=
        add_le_add hsq hp
      _ = _ := by ring

  have hN :
      N - 1 = 2 * (h - 1) + R := by
    change
      2 * Complex.I * ((B * e : ℝ) : ℂ) * Q - 1 =
        2 * (h - 1) + R
    rw [hscaled]
    unfold R
    ring

  constructor

  · change ‖N - 1‖ ≤ _
    rw [hN]
    calc
      _ ≤ ‖2 * (h - 1)‖ + ‖R‖ :=
        norm_add_le _ _
      _ ≤ 2 * (U * e) +
          (U ^ 2 + 4 * K ^ 2 * M) * e ^ 2 := by
        rw [Complex.norm_mul]
        norm_num
        exact add_le_add
          (mul_le_mul_of_nonneg_left hh (by norm_num))
          hR
      _ = _ := by ring

  · have hNi : N.im = 2 * B * e * Q.re := by
      unfold N
      simp [Complex.mul_re, Complex.mul_im] <;> ring <;> exact Or.inl True.intro

    have hlin :
        N.im - 2 * e =
          2 * (h.im - e) + R.im := by
      have H := congrArg Complex.im hN
      norm_num [Complex.sub_im,
        Complex.add_im, Complex.mul_im] at H
      linarith only [H]

    have hRi :=
      (Complex.abs_im_le_norm R).trans hR

    rw [← hNi, hlin]

    calc
      _ ≤ |2 * (h.im - e)| + |R.im| :=
        abs_add_le _ _
      _ = 2 * |h.im - e| + |R.im| := by
        rw [abs_mul, abs_of_nonneg
          (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (V * e ^ 2) +
          (U ^ 2 + 4 * K ^ 2 * M) * e ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_left him (by norm_num))
          hRi
      _ = _ := by ring

/-- Explicit positive real curvature margin. -/
theorem tempoSaddle_curvature_positive
    {Q : ℂ} {B e E : ℝ}
    (hB : 0 < B)
    (he : 0 < e)
    (hsmall : E * e ≤ 1)
    (herr : |2 * B * e * Q.re - 2 * e|
      ≤ E * e ^ 2) :
    1 / (2 * B) ≤ Q.re ∧ 0 < Q.re := by

  have hlo := (abs_le.mp herr).1

  have hEe :
      (E * e) * e ≤ e := by
    simpa using
      mul_le_mul_of_nonneg_right hsmall he.le

  have hmul :
      1 * e ≤ (2 * B * Q.re) * e := by
    nlinarith only [hlo, hEe]

  have hge : 1 ≤ 2 * B * Q.re :=
    (le_of_mul_le_mul_right hmul he)

  have hpos : 0 < 2 * B := by positivity

  have hlow : 1 / (2 * B) ≤ Q.re :=
    (div_le_iff₀ hpos).mpr
      (by simpa [mul_comm] using hge)

  exact ⟨hlow, (div_pos one_pos hpos).trans_le hlow⟩

end

end Nuttall.DeficitII
