import Nuttall.WeightedThetaTransform
import Nuttall.ThetaAuxiliary
import Nuttall.WitnessParity
import Mathlib.Analysis.Calculus.SmoothSeries

namespace Nuttall

private noncomputable def gaussianPiece (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp t * Real.exp (-(n:ℝ)^2*Real.pi*Real.exp (4*t))

private theorem gaussianPiece_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (gaussianPiece n) (gaussianPiece n t-4*auxiliarySummand n t) t := by
  have ht4 : HasDerivAt (fun s : ℝ => 4*s) 4 t := by
    simpa using (hasDerivAt_id t).const_mul 4
  have h4 := (Real.hasDerivAt_exp (4*t)).comp t ht4
  have ha := h4.const_mul (-(n:ℝ)^2*Real.pi)
  have he := (Real.hasDerivAt_exp (-(n:ℝ)^2*Real.pi*Real.exp (4*t))).comp t ha
  have H := (Real.hasDerivAt_exp t).mul he
  convert H using 1
  · rfl
  · simp only [gaussianPiece,auxiliarySummand,Function.comp_apply]
    rw [show (5:ℝ)*t=t+4*t by ring,Real.exp_add]
    ring

private theorem gaussianPiece_summable (t : ℝ) : Summable (fun n => gaussianPiece n t) := by
  let q := Real.pi*Real.exp (4*t)
  have hq : 0 < q := by dsimp [q]; positivity
  convert (W5.theta_gaussian_polynomial_summable 0 q hq).mul_left (Real.exp t) using 1
  funext n
  simp only [pow_zero,one_mul,gaussianPiece,q]
  congr 2
  ring

private noncomputable def gaussianDerivativeEnvelope (a b : ℝ) (n : ℕ) : ℝ :=
  (Real.exp b+4*((n:ℝ)^2*Real.pi*Real.exp (5*b)))*
    Real.exp (-(n:ℝ)^2*Real.pi*Real.exp (4*a))

private theorem gaussianDerivativeEnvelope_summable (a b : ℝ) :
    Summable (gaussianDerivativeEnvelope a b) := by
  let q := Real.pi*Real.exp (4*a)
  have hq : 0 < q := by dsimp [q]; positivity
  have H := ((W5.theta_gaussian_polynomial_summable 0 q hq).mul_left (Real.exp b)).add
    ((W5.theta_gaussian_polynomial_summable 2 q hq).mul_left (4*Real.pi*Real.exp (5*b)))
  convert H using 1
  funext n
  have he : -q*(n:ℝ)^2 = -(n:ℝ)^2*Real.pi*Real.exp (4*a) := by dsimp [q]; ring
  simp only [gaussianDerivativeEnvelope,pow_zero,one_mul,he]
  ring

private theorem gaussianDerivative_le_envelope (a b t : ℝ) (n : ℕ)
    (ha : a ≤ t) (hb : t ≤ b) :
    ‖gaussianPiece n t-4*auxiliarySummand n t‖ ≤ gaussianDerivativeEnvelope a b n := by
  let B (s : ℝ) := (n:ℝ)^2*Real.pi*Real.exp (5*s)
  let E (s : ℝ) := Real.exp (-(n:ℝ)^2*Real.pi*Real.exp (4*s))
  have hB : B t ≤ B b := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hE : E t ≤ E a := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (by linarith))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) Real.pi_pos.le)
  have HB : 0 ≤ B t := by dsimp [B]; positivity
  have HE : 0 ≤ E t := by dsimp [E]; positivity
  have hpoly : |Real.exp t-4*B t| ≤ Real.exp b+4*B b := by
    have H := Real.exp_le_exp.mpr hb
    have H₀ := (Real.exp_pos t).le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  change ‖Real.exp t*E t-4*(B t*E t)‖ ≤ (Real.exp b+4*B b)*E a
  rw [show Real.exp t*E t-4*(B t*E t) = (Real.exp t-4*B t)*E t by ring,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg HE]
  exact mul_le_mul hpoly hE HE (by dsimp [B]; positivity)

private theorem gaussianPieces_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t => ∑' n, gaussianPiece n t)
      ((∑' n, gaussianPiece n t)-4*auxiliaryTheta t) t := by
  have ht : t ∈ Set.Ioo (t-1) (t+1) := by constructor <;> linarith
  have H := hasDerivAt_tsum_of_isPreconnected
    (gaussianDerivativeEnvelope_summable (t-1) (t+1))
    isOpen_Ioo isPreconnected_Ioo
    (fun n s _ => gaussianPiece_hasDerivAt n s)
    (fun n s hs => gaussianDerivative_le_envelope (t-1) (t+1) s n hs.1.le hs.2.le)
    ht (gaussianPiece_summable t) ht
  rw [(gaussianPiece_summable t).tsum_sub ((auxiliarySummand_summable t).mul_left 4),
    tsum_mul_left] at H
  exact H

private theorem weightedTheta_eq_gaussianPieces (t : ℝ) :
    weightedTheta t = 2*(∑' n, gaussianPiece n t)-Real.exp t := by
  have hs := (gaussianPiece_summable t).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hs
  have hzero : gaussianPiece 0 t = Real.exp t := by simp [gaussianPiece]
  have hterm (n : ℕ) : gaussianPiece (n+1) t =
      Real.exp t*Real.exp (-(Real.pi*((n:ℝ)+1)^2*Real.exp (4*t))) := by
    unfold gaussianPiece
    push_cast
    rw [mul_comm Real.pi (((n:ℝ)+1)^2)]
    congr 2 <;> ring
  simp only [hzero,hterm,tsum_mul_left] at hs
  rw [weightedTheta_eq_tsum,← hs]
  ring

theorem weightedTheta_hasDerivAt_direct (t : ℝ) :
    HasDerivAt weightedTheta (weightedTheta t-8*auxiliaryTheta t) t := by
  have H := ((gaussianPieces_hasDerivAt t).const_mul 2).sub (Real.hasDerivAt_exp t)
  convert H using 1
  · funext x
    exact weightedTheta_eq_gaussianPieces x
  · rw [weightedTheta_eq_gaussianPieces]
    ring

/-- Actual real-axis evenness of the theta kernel. This direct form
uses the existing compiled auxiliary series, without rebuilding a
separate wrapper around the parity argument. -/
theorem phi_even_direct : Function.Even W5.Phi :=
  kernel_even_of_weighted_auxiliary weightedTheta_even
    (fun t => (auxiliaryTheta_hasDerivAt t).differentiableAt)
    weightedTheta_hasDerivAt_direct twice_phi_eq_neg_deriv_add

#print axioms phi_even_direct

end Nuttall
