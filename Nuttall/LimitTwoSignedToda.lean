import Nuttall.LimitTwoTodaJetCondensation
import Nuttall.LimitTwoRRExtrapolation
import Nuttall.LimitTwoFirstModeTailMoment

/-! Exact signed Toda ratios for the true and first physical theta.
No asymptotic envelope is assumed or asserted here. -/
namespace Nuttall.LimitTwo
open Filter
open scoped ContDiff Topology BigOperators

noncomputable def signedTodaJet (p : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  kernelMinorSign p * wronskian f p t

theorem signedTodaJet_differential_identity (p : ℕ) (f : ℝ → ℝ)
    (hg : ∀ i t, HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i+1) f t) t)
    (t : ℝ) (hA : wronskian f p t ≠ 0) :
    signedTodaJet p f t * signedTodaJet (p+2) f t =
      (deriv (signedTodaJet (p+1) f) t)^2 -
        signedTodaJet (p+1) f t * deriv (deriv (signedTodaJet (p+1) f)) t := by
  have H := wronskian_differential_toda p f hg t hA
  unfold signedTodaJet
  simp only [deriv_const_mul_field',mul_pow,kSign_sq,one_mul]
  calc
    _ = (kernelMinorSign p * kernelMinorSign (p+2)) *
        (wronskian f p t * wronskian f (p+2) t) := by ring
    _ = -(wronskian f p t * wronskian f (p+2) t) := by rw [kSign_adjacent_mul,neg_one_mul]
    _ = _ := by
      rw [H]
      have E : kernelMinorSign (p+1)*kernelMinorSign (p+1)=1 := by
        rw [← pow_two,kSign_sq]
      linear_combination ((wronskian f (p+1) t)*(deriv (deriv (wronskian f (p+1))) t))*E

/-- A smooth function differentiates from each Hankel jet to its next jet. -/
theorem smooth_hasJetDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i+1) f t) t := by
  rw [iteratedDeriv_succ]
  have H : ContDiff ℝ ∞ (iteratedDeriv i f) := by
    induction i with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ i ih => simpa only [iteratedDeriv_succ] using (contDiff_infty_iff_deriv.1 ih).2
  exact (H.differentiable (by simp) t).hasDerivAt

theorem wronskian_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℕ) :
    ContDiff ℝ ∞ (wronskian f p) := by
  have F (m : ℕ) : ContDiff ℝ ∞ (iteratedDeriv m f) := by
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ m ih => simpa only [iteratedDeriv_succ] using (contDiff_infty_iff_deriv.1 ih).2
  unfold wronskian
  simp only [Matrix.det_apply',Matrix.of_apply]
  fun_prop

/-- Signed logarithmic Toda identity, with the true sign of the
neighboring product and a justified positive logarithm. -/
theorem signedTodaJet_ratio_eq_neg_log_curvature (p : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (t : ℝ) (hA : wronskian f p t ≠ 0)
    (hP : 0 < signedTodaJet (p+1) f t) :
    (signedTodaJet p f t * signedTodaJet (p+2) f t)/(signedTodaJet (p+1) f t)^2 =
      -deriv (deriv (fun x => Real.log (signedTodaJet (p+1) f x))) t := by
  have H := signedTodaJet_differential_identity p f (smooth_hasJetDeriv hf) t hA
  have hS : ContDiff ℝ ∞ (signedTodaJet (p+1) f) := by
    exact contDiff_const.mul (wronskian_smooth hf _)
  have hd (x : ℝ) : DifferentiableAt ℝ (signedTodaJet (p+1) f) x :=
    hS.differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (deriv (signedTodaJet (p+1) f)) t :=
    ((contDiff_infty_iff_deriv.1 hS).2).differentiable (by simp) t
  rw [H,deriv_deriv_log_of_pos hP (hd t).hasDerivAt hd2.hasDerivAt
    (Eventually.of_forall hd)]
  field_simp
  ring

/-- The first physical theta mode, with all its true tail iterates, is smooth. -/
theorem todaFirstMode_contDiff (m : ℕ) : ContDiff ℝ ∞ (psiFirstMode m) := by
  induction m with
  | zero =>
    change ContDiff ℝ ∞ (W5.phiSummand 1)
    unfold W5.phiSummand
    fun_prop
  | succ m ih =>
    apply contDiff_infty_iff_deriv.2
    refine ⟨fun t => (psiFirstMode_succ_hasDerivAt m t).differentiableAt,?_⟩
    rw [funext (fun t => (psiFirstMode_succ_hasDerivAt m t).deriv)]
    exact ih.neg

/-- The full-theta Toda relation at its actual RR level. Here r>p+1
is precisely what ensures strict positivity of both minors used in
the logarithm and the central nonvanishing requirement. -/
theorem thetaToda_ratio_eq_neg_log_curvature_of_RR {p m r : ℕ}
    (hm : p+1 ≤ m+1) (hr : p+1 < r)
    (hRR : reverseSignRegular (psi m) r) {t : ℝ} (ht : 0 < t) :
    (signedThetaHankel p m t*signedThetaHankel (p+2) m t)/
      (signedThetaHankel (p+1) m t)^2 =
      -deriv (deriv (fun x => Real.log (signedThetaHankel (p+1) m x))) t := by
  have hSmall : 0 < signedThetaHankel p m t :=
    signed_wronskian_psi_of_reverseSignRegular hRR (by omega) (by omega) ht
  have hMain : 0 < signedTodaJet (p+1) (psi m) t :=
    signed_wronskian_psi_of_reverseSignRegular hRR hm hr ht
  exact signedTodaJet_ratio_eq_neg_log_curvature p (psi m) (contDiff_psi m) t
    (mul_ne_zero_iff.mp hSmall.ne').2 hMain

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.signedTodaJet_ratio_eq_neg_log_curvature
#print axioms Nuttall.LimitTwo.thetaToda_ratio_eq_neg_log_curvature_of_RR
