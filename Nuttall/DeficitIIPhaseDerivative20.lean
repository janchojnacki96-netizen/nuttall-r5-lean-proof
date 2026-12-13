import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

namespace Nuttall.DeficitII

noncomputable section

def tempoLogAmplitude
    (q e : ℝ) (S L : ℂ) : ℝ :=
  q * S.re - Real.log q / 2 -
    (3 / 2) * Real.log e + L.re

def tempoUnwrappedPhase
    (q : ℝ) (S L : ℂ) : ℝ :=
  q * S.im + L.im

/-- Exact chain rule along a real parameter.
For epsilon use e'=1, for lambda use e'=0. -/
theorem tempoPhaseAmplitude_hasDerivAt
    (q : ℝ) (e : ℝ → ℝ)
    (S L : ℝ → ℂ)
    {x e' : ℝ} {S' L' : ℂ}
    (he : 0 < e x)
    (hed : HasDerivAt e e' x)
    (hS : HasDerivAt S S' x)
    (hL : HasDerivAt L L' x) :
    HasDerivAt
      (fun t => tempoLogAmplitude q (e t) (S t) (L t))
      (q * S'.re - (3 / 2) * (e' / e x) + L'.re) x ∧
    HasDerivAt
      (fun t => tempoUnwrappedPhase q (S t) (L t))
      (q * S'.im + L'.im) x := by

  have hSr :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hS

  have hSi :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hS

  have hLr :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hL

  have hLi :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hL

  have hlog := hed.log he.ne'

  constructor

  · have hh :=
      (((hSr.const_mul q).sub_const
        (Real.log q / 2)).sub
          (hlog.const_mul (3 / 2 : ℝ))).add hLr

    simpa only [tempoLogAmplitude, Pi.add_apply, Pi.sub_apply] using hh

  · simpa only [tempoUnwrappedPhase, Pi.add_apply] using
      (hSi.const_mul q).add hLi

/-- Quantitative passage from (9) and the bounded
derivatives of log P to all four bounds in (20). -/
theorem tempoPhase20_bounds
    {q e B C L0 : ℝ}
    {Se Sl Le Ll : ℂ}
    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hC : 0 ≤ C)
    (hL : 0 ≤ L0)
    (hscale : 1 ≤ q * e ^ 3)
    (hSeR : |Se.re + 2 * B * e| ≤ C * e ^ 2)
    (hSlR : |Sl.re - 2 * B * e| ≤ C * e ^ 2)
    (hSeI : |Se.im + 2 * B| ≤ C * e)
    (hSlI : |Sl.im| ≤ C * e)
    (hLe : ‖Le‖ ≤ L0)
    (hLl : ‖Ll‖ ≤ L0) :
    |q * Se.re - 3 / (2 * e) + Le.re +
        2 * B * q * e|
      ≤ (C + L0 + 2) * q * e ^ 2 ∧
    |q * Sl.re + Ll.re - 2 * B * q * e|
      ≤ (C + L0 + 2) * q * e ^ 2 ∧
    |q * Se.im + Le.im + 2 * B * q|
      ≤ (C + L0 + 2) * q * e ∧
    |q * Sl.im + Ll.im|
      ≤ (C + L0 + 2) * q * e := by

  have hInv : 1 / e ≤ q * e ^ 2 := by
    apply (div_le_iff₀ he).mpr
    convert hscale using 1 <;> ring

  have he2 : e ^ 2 ≤ e := by
    nlinarith only
      [mul_nonneg he.le (sub_nonneg.mpr he1)]

  have he3 : e ^ 3 ≤ e ^ 2 := by
    calc
      e ^ 3 = e ^ 2 * e := by ring
      _ ≤ e ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left he1 (sq_nonneg _)
      _ = e ^ 2 := mul_one _

  have hq2 : 1 ≤ q * e ^ 2 :=
    hscale.trans
      (mul_le_mul_of_nonneg_left he3 hq.le)

  have hq1 : 1 ≤ q * e :=
    hq2.trans
      (mul_le_mul_of_nonneg_left he2 hq.le)

  have hLeR := (Complex.abs_re_le_norm Le).trans hLe
  have hLeI := (Complex.abs_im_le_norm Le).trans hLe
  have hLlR := (Complex.abs_re_le_norm Ll).trans hLl
  have hLlI := (Complex.abs_im_le_norm Ll).trans hLl

  have hPenalty :
      |-(3 / (2 * e))| ≤
        (3 / 2) * (q * e ^ 2) := by

    rw [abs_neg, abs_of_nonneg (by positivity)]

    calc
      3 / (2 * e) = (3 / 2) * (1 / e) := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hInv (by norm_num)

  have hL2 : L0 ≤ L0 * (q * e ^ 2) := by
    simpa using mul_le_mul_of_nonneg_left hq2 hL

  have hL1 : L0 ≤ L0 * (q * e) := by
    simpa using mul_le_mul_of_nonneg_left hq1 hL

  have hmul {x y : ℝ} (hh : |x| ≤ y) :
      |q * x| ≤ q * y := by
    rw [abs_mul, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left hh hq.le

  refine ⟨?_, ?_, ?_, ?_⟩

  · rw [show
      q * Se.re - 3 / (2 * e) + Le.re +
        2 * B * q * e =
      (q * (Se.re + 2 * B * e) +
        (-(3 / (2 * e)))) + Le.re by ring]

    calc
      _ ≤ |q * (Se.re + 2 * B * e) +
          (-(3 / (2 * e)))| + |Le.re| :=
        abs_add_le _ _
      _ ≤
          (|q * (Se.re + 2 * B * e)| +
            |-(3 / (2 * e))|) + |Le.re| :=
        add_le_add_left (abs_add_le _ _) _
      _ ≤ q * (C * e ^ 2) +
          (3 / 2) * (q * e ^ 2) + L0 :=
        add_le_add
          (add_le_add (hmul hSeR) hPenalty) hLeR
      _ ≤ _ := by
        linarith only [hL2, hq2]

  · rw [show
      q * Sl.re + Ll.re - 2 * B * q * e =
        q * (Sl.re - 2 * B * e) + Ll.re by ring]

    exact (abs_add_le _ _).trans
      ((add_le_add (hmul hSlR) hLlR).trans
        (by linarith only [hL2, hq2]))

  · rw [show
      q * Se.im + Le.im + 2 * B * q =
        q * (Se.im + 2 * B) + Le.im by ring]

    exact (abs_add_le _ _).trans
      ((add_le_add (hmul hSeI) hLeI).trans
        (by linarith only [hL1, hq1]))

  · exact (abs_add_le _ _).trans
      ((add_le_add (hmul hSlI) hLlI).trans
        (by linarith only [hL1, hq1]))

end

end Nuttall.DeficitII
