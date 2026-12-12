import Nuttall.DeficitIIPhysicalTime
import Nuttall.DeficitIIFirstModeD10
import Nuttall.LimitTwoMellinTailLine
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! A13: continuity of the actual first-mode determinant
on a common original Mellin line Re z = c.
No determinant nonvanishing is used. -/
namespace Nuttall.DeficitII

open Complex MeasureTheory Set
open Nuttall.DeficitI Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.TruncatedDeformation Nuttall.LimitTwo
open scoped Topology NNReal

noncomputable section

/-- Continuity of the actual Lambert branch follows from its exact
logarithmic equation, without differentiation of W. -/
theorem tempo_physicalW_abs_sub_le (q : ℕ) (hq : 0 < q)
    (t s : ℝ) :
    |tempoPhysicalW q hq t - tempoPhysicalW q hq s| ≤
      4*|t-s| := by
  have ht := tempo_physicalW_log_eq q hq t
  have hs := tempo_physicalW_log_eq q hq s
  unfold tempoLambertOffset at ht hs
  by_cases h : tempoPhysicalW q hq t ≤ tempoPhysicalW q hq s
  · have hl := Real.log_le_log (tempo_physicalW_pos q hq t) h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [ht,hs,hl,le_abs_self (t-s)]
  · have h' := (lt_of_not_ge h).le
    have hl := Real.log_le_log (tempo_physicalW_pos q hq s) h'
    have hb : s-t ≤ |t-s| := by
      rw [abs_sub_comm t s]
      exact le_abs_self _
    rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith only [ht,hs,hl,hb]

theorem tempo_physicalW_continuous_A13 (q : ℕ) (hq : 0 < q) :
    Continuous (tempoPhysicalW q hq) := by
  have H : LipschitzWith 4 (tempoPhysicalW q hq) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro t s
    simpa [Real.dist_eq] using tempo_physicalW_abs_sub_le q hq t s
  exact H.continuous

/-- Use the literal inverse convention of the physical Mellin modules. -/
def tempoCommonEps (q : ℕ) (hq : 0 < q) (t : ℝ) : ℝ :=
  (tempoPhysicalW q hq t)⁻¹

def tempoCommonD (q : ℕ) (hq : 0 < q) (t : ℝ) : ℝ :=
  4*(q:ℝ)*tempoCommonEps q hq t

theorem tempo_commonD_pos (q : ℕ) (hq : 0 < q) (t : ℝ) :
    0 < tempoCommonD q hq t := by
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  exact mul_pos (mul_pos (by norm_num) hqR)
    (inv_pos.mpr (tempo_physicalW_pos q hq t))

theorem tempo_commonD_continuous (q : ℕ) (hq : 0 < q) :
    Continuous (tempoCommonD q hq) := by
  have H := (tempo_physicalW_continuous_A13 q hq).inv₀
    (fun t => (tempo_physicalW_pos q hq t).ne')
  exact continuous_const.mul H

/-- Raw full transform = reflected integrated first mode times its
literal Dirichlet series, with the original Mellin convention. -/
private theorem tempo_raw_mellin_first_factor (m : ℕ) (z : ℂ) :
    mellinWeight m z =
      mellinIntegratedModeFactor Real.pi m (-z)*mellinZ z := by
  simp only [mellinWeight, mellinIntegratedModeFactor, mellinModeFactor,
    neg_inv, neg_neg, sub_neg_eq_add]
  rw [show (5:ℂ)+z = z+5 by ring,
    show (-z-1)/4 = -(z+1)/4 by ring]
  ring

/-- Remove only the Dirichlet factor on the old guarded line.
No division by the first mode or by a determinant occurs. -/
theorem tempo_firstModeWeight_reflected
    {q : ℕ} (hq : 0 < q) (t : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t)) (w : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*w.re →
      firstModeWeight q d ε w =
        ((d/mellinNormalizer q d:ℝ):ℂ) *
          mellinIntegratedModeFactor Real.pi (2*q) (-((d:ℂ)*w)) *
            Complex.exp (-((d:ℂ)*w)*(t:ℂ)) := by
  intro ε d hw
  have hε : 0 < ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := by dsimp [d]; positivity
  have hdom : 1 < d*w.re := (by norm_num : (1:ℝ)<128).trans_le hw
  have hz : 1 < ((d:ℂ)*w).re := by
    simpa [Complex.mul_re] using hdom
  have hZ : zetaFactor d w = 1+dirichletTail d w := by
    unfold zetaFactor
    rw [← mellinZ_eq_riemannZeta hz, mellinZ_eq_one_add_tail hdom]
  have hJ0 : 1+dirichletTail d w ≠ 0 := by
    intro h
    have B := (physical_factor_data hd hw).2.2.1
    rw [hZ,h,zero_sub,norm_neg,norm_one] at B
    norm_num at B
  have H := (scaledMellinWeight_eq_physical_exp (w:=w) hq t hX hw).trans
    (fullWeight_eq_firstMode_mul (q:=q) (ε:=ε) hd hw)
  rw [scaledMellinWeight, tempo_raw_mellin_first_factor,
    mellinZ_eq_one_add_tail hdom] at H
  apply mul_right_cancel₀ hJ0
  calc
    _ = _ := H.symm
    _ = _ := by ring

/-- Reflected fixed-line integrand: the original upward line c is
represented by -c after reflection of both coordinates. -/
def tempoFixedLineIntegrand (q j : ℕ) (c t y : ℝ) : ℂ :=
  let z := mellinLinePoint (-c) y
  z^j*mellinIntegratedModeFactor Real.pi (2*q) z *
    Complex.exp (z*(t:ℂ))

abbrev tempoFirstModeFixedMoment (q j : ℕ) (c t : ℝ) : ℂ :=
  mellinLineTimeIntegral (-c) (mellinIntegratedModeFactor Real.pi (2*q)) j t

/-- Uniform integrable majorant on the entire compact time window. -/
theorem tempo_fixedLine_majorant (q j : ℕ) {c : ℝ} (hc : 0 < c)
    (a b : ℝ) :
    let m (y : ℝ) := Real.exp (-c*a) *
      ‖(mellinLinePoint (-c) y)^j *
        mellinIntegratedModeFactor Real.pi (2*q) (mellinLinePoint (-c) y)‖
    Integrable m ∧ ∀ t ∈ Icc a b, ∀ y : ℝ,
      ‖tempoFixedLineIntegrand q j c t y‖ ≤ m y := by
  intro m
  have hi : Integrable (fun y : ℝ =>
      (mellinLinePoint (-c) y)^j *
        mellinIntegratedModeFactor Real.pi (2*q) (mellinLinePoint (-c) y)) :=
    mellinIntegratedModeFactor_vertical_pow_integrable
      (neg_lt_zero.mpr hc) Real.pi_pos (2*q) j
  refine ⟨hi.norm.const_mul _, ?_⟩
  intro t ht y
  have he : ‖Complex.exp (mellinLinePoint (-c) y*(t:ℂ))‖ =
      Real.exp (-c*t) := by
    simp [Complex.norm_exp, Complex.mul_re, mellinLinePoint_re]
  have hle : -c*t ≤ -c*a :=
    mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.mpr hc.le)
  unfold tempoFixedLineIntegrand
  dsimp only [m]
  rw [norm_mul,he]
  calc
    _ ≤ _ * Real.exp (-c*a) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg _)
    _ = _ := by rw [mul_comm]

/-- Reuse the already checked dominated differentiation theorem. -/
theorem tempo_fixedMoment_continuous (q j : ℕ) {c : ℝ} (hc : 0 < c) :
    Continuous (tempoFirstModeFixedMoment q j c) := by
  apply continuous_iff_continuousAt.2
  intro t
  have hneg : -c < 0 := neg_lt_zero.mpr hc
  exact (mellinLineTimeIntegral_hasDerivAt_succ
    (continuous_mellinIntegratedModeFactor_on_line hneg Real.pi_pos (2*q))
    (mellinIntegratedModeFactor_vertical_pow_integrable hneg Real.pi_pos (2*q) j)
    (mellinIntegratedModeFactor_vertical_pow_integrable hneg Real.pi_pos (2*q) (j+1)) t).continuousAt

/-- Moment multiplier; it equals (-1)^j / (K_q(d) d^j).
This is not a new determinant-sign normalization. -/
def tempoFirstModeMomentScale (q j : ℕ) (d : ℝ) : ℂ :=
  (-(d:ℂ)⁻¹)^j / (mellinNormalizer q d:ℂ)

/-- Exact change of variable from A10's literal first-mode moment
at w.re=c/d to the original fixed Mellin line. -/
theorem tempo_firstModeMoment_eq_fixedLine
    {q : ℕ} (hq : 0 < q) (j : ℕ) (t c : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t)) (hc : 128 ≤ c) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    normalizedStraightMoment (firstModeWeight q d ε) (c/d) j =
      tempoFirstModeMomentScale q j d * tempoFirstModeFixedMoment q j c t := by
  intro ε d
  have hε : 0 < ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := by dsimp [d]; positivity
  have hdC : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  let S := tempoFirstModeMomentScale q j d
  let f := tempoFixedLineIntegrand q j c t
  have hline : d*(c/d) = c := by
    field_simp [hd.ne'] <;> ring
  have hpoint (y : ℝ) : (cartPoint (c/d) y)^j *
      firstModeWeight q d ε (cartPoint (c/d) y) =
        ((d:ℂ)*S)*f ((-d)*y) := by
    let w := cartPoint (c/d) y
    let z := mellinLinePoint (-c) ((-d)*y)
    have hz : z = -((d:ℂ)*w) := by
      dsimp only [z,w,cartPoint,mellinLinePoint]
      push_cast
      field_simp [hdC] <;> ring
    have hww : w = (-(d:ℂ)⁻¹)*z := by
      rw [hz]
      field_simp [hdC] <;> ring
    have hw : 128 ≤ d*w.re := by
      change 128 ≤ d*(cartPoint (c/d) y).re
      rwa [cartPoint_re,hline]
    have hF := tempo_firstModeWeight_reflected hq t hX w hw
    change firstModeWeight q d ε w =
      ((d / mellinNormalizer q d : ℝ) : ℂ) *
        mellinIntegratedModeFactor Real.pi (2*q) (-((d:ℂ)*w)) *
        Complex.exp ((-((d:ℂ)*w))*(t:ℂ)) at hF
    change w^j*firstModeWeight q d ε w =
      ((d:ℂ)*S)*(z^j*mellinIntegratedModeFactor Real.pi (2*q) z *
        Complex.exp (z*(t:ℂ)))
    rw [hF, ← hz, hww, mul_pow]
    dsimp only [S,tempoFirstModeMomentScale]
    push_cast
    ring
  have hInt : (∫ y : ℝ, ((d:ℂ)*S)*f ((-d)*y)) =
      S*(∫ y : ℝ, f y) := by
    rw [integral_const_mul, Measure.integral_comp_mul_left]
    have hAbs : |(-d)⁻¹| = d⁻¹ := by
      rw [abs_inv, abs_neg, abs_of_pos hd]
    rw [hAbs,Algebra.smul_def]
    change ((d:ℂ)*S)*(((d⁻¹:ℝ):ℂ)*(∫ y : ℝ, f y)) = _
    rw [Complex.ofReal_inv]
    field_simp [hdC] <;> ring
  unfold normalizedStraightMoment
  simp_rw [hpoint]
  rw [hInt]
  change ((1/(2*Real.pi):ℝ):ℂ)*(S*(∫ y : ℝ, f y)) =
    S*(((1/(2*Real.pi):ℝ):ℂ)*(∫ y : ℝ, f y))
  ring

/-- The multiplier is continuous on every positive continuous scale. -/
theorem tempo_firstModeMomentScale_continuous (q j : ℕ) (D : ℝ → ℝ)
    (hD : Continuous D) (hpos : ∀ t, 0 < D t) :
    Continuous (fun t => tempoFirstModeMomentScale q j (D t)) := by
  have hpow : Continuous (fun t => (D t)^((11:ℝ)/4-2*q)) :=
    hD.rpow_const (fun t => Or.inl (hpos t).ne')
  have hK : Continuous (fun t => mellinNormalizer q (D t)) := by
    unfold mellinNormalizer
    exact (continuous_const.mul hpow).div_const _
  have hDc : Continuous (fun t => (D t:ℂ)) := Complex.continuous_ofReal.comp hD
  have hKc : Continuous (fun t => (mellinNormalizer q (D t):ℂ)) :=
    Complex.continuous_ofReal.comp hK
  have hi : Continuous (fun t => (D t:ℂ)⁻¹) := hDc.inv₀
    (fun t => Complex.ofReal_ne_zero.mpr (hpos t).ne')
  unfold tempoFirstModeMomentScale
  exact (hi.neg.pow j).div₀ hKc
    (fun t => Complex.ofReal_ne_zero.mpr (mellinNormalizer_pos q (hpos t)).ne')

theorem tempo_firstMode_moment_continuous_commonLine
    {q : ℕ} (hq : 0 < q) (j : ℕ) {c : ℝ} (hc : 128 ≤ c) :
    Continuous (fun t : ℝ => normalizedStraightMoment
      (firstModeWeight q (tempoCommonD q hq t) (tempoCommonEps q hq t))
      (c/tempoCommonD q hq t) j) := by
  have heq : (fun t : ℝ => normalizedStraightMoment
      (firstModeWeight q (tempoCommonD q hq t) (tempoCommonEps q hq t))
      (c/tempoCommonD q hq t) j) =
      (fun t => tempoFirstModeMomentScale q j (tempoCommonD q hq t) *
        tempoFirstModeFixedMoment q j c t) := by
    funext t
    exact tempo_firstModeMoment_eq_fixedLine hq j t c
      (mul_pos Real.pi_pos (Real.exp_pos _)) hc
  rw [heq]
  exact (tempo_firstModeMomentScale_continuous q j (tempoCommonD q hq)
    (tempo_commonD_continuous q hq) (tempo_commonD_pos q hq)).mul
      (tempo_fixedMoment_continuous q j ((by norm_num : (0:ℝ)<128).trans_le hc))

/-- Literal first-mode determinant, without any nonvanishing hypothesis. -/
theorem tempo_firstMode_det_continuous_commonLine
    {q : ℕ} (hq : 0 < q) (p : ℕ) {c : ℝ} (hc : 128 ≤ c) :
    Continuous (fun t : ℝ => (firstModeMomentMatrix q p
      (tempoCommonD q hq t) (tempoCommonEps q hq t)
      (c/tempoCommonD q hq t)).det) := by
  have hM : Continuous (fun t : ℝ => firstModeMomentMatrix q p
      (tempoCommonD q hq t) (tempoCommonEps q hq t)
      (c/tempoCommonD q hq t)) := by
    apply continuous_matrix
    intro i j
    exact tempo_firstMode_moment_continuous_commonLine hq (i.val+j.val) hc
  exact hM.matrix_det

/-- The exact ContinuousOn premise of A12, for an arbitrary continuous
physical time map, on one common original line d(x)*x₀(x)=c. -/
theorem tempo_firstMode_det_re_continuousOn_commonLine
    {q : ℕ} (hq : 0 < q) (p : ℕ) {c : ℝ} (hc : 128 ≤ c)
    {s : Set ℝ} (t x₀ : ℝ → ℝ) (ht : ContinuousOn t s)
    (hline : ∀ x ∈ s, tempoCommonD q hq (t x)*x₀ x = c) :
    ContinuousOn (fun x => (firstModeMomentMatrix q p
      (tempoCommonD q hq (t x)) (tempoCommonEps q hq (t x)) (x₀ x)).det.re) s := by
  have H := (Complex.continuous_re.comp
    (tempo_firstMode_det_continuous_commonLine hq p hc)).comp_continuousOn' ht
  refine H.congr ?_
  intro x hx
  have he : x₀ x = c/tempoCommonD q hq (t x) := by
    apply (eq_div_iff (tempo_commonD_pos q hq (t x)).ne').2
    rw [mul_comm]
    exact hline x hx
  dsimp only [Function.comp_apply]
  rw [he]

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.tempo_physicalW_continuous_A13
#print axioms Nuttall.DeficitII.tempo_firstModeWeight_reflected
#print axioms Nuttall.DeficitII.tempo_fixedLine_majorant
#print axioms Nuttall.DeficitII.tempo_firstModeMoment_eq_fixedLine
#print axioms Nuttall.DeficitII.tempo_firstMode_det_continuous_commonLine
#print axioms Nuttall.DeficitII.tempo_firstMode_det_re_continuousOn_commonLine
