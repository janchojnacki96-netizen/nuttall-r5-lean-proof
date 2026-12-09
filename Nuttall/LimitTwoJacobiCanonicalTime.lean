import Nuttall.LimitTwoJacobiLogContinuity
import Nuttall.LimitTwoJacobiMixedSlope

/-! The logarithmic derivative ratio is the time derivative of the
exact chosen branch, rather than merely an unnamed local logarithm. -/
namespace Nuttall.LimitTwo

open Complex Filter Set
open scoped Topology

theorem hasDerivAt_log_of_continuous_of_exp {L F : ℝ → ℂ} {t : ℝ}
    (hL : ContinuousAt L t) (hExp : (fun v => Complex.exp (L v)) =ᶠ[𝓝 t] F)
    (hF : DifferentiableAt ℝ F t) :
    HasDerivAt L (deriv F t / F t) t := by
  have hF₀ : F t ≠ 0 := hExp.eq_of_nhds ▸ Complex.exp_ne_zero (L t)
  let G (v : ℝ) := F v/F t
  have hG₁ : G t=1 := div_self hF₀
  have hOne : (1:ℂ) ∈ slitPlane := one_mem_slitPlane
  have hLog := Complex.hasDerivAt_log (show G t ∈ slitPlane from hG₁ ▸ hOne)
  have H := hLog.scomp t (hF.hasDerivAt.div_const (F t))
  have HH : HasDerivAt (fun v => Complex.log (G v)+L t) (deriv F t/F t) t := by
    convert H.add_const (L t) using 1 <;> simp [Function.comp_def,G,hG₁]
  have Hdiff : ContinuousAt (fun v => (L v-L t).im) t :=
    continuous_im.continuousAt.comp (hL.sub continuousAt_const)
  have HE : ∀ᶠ v in 𝓝 t, (L v-L t).im ∈ Ioo (-Real.pi) Real.pi :=
    Hdiff.eventually (Ioo_mem_nhds (by simpa using Real.pi_pos) (by simpa using Real.pi_pos))
  apply HH.congr_of_eventuallyEq
  filter_upwards [HE,hExp] with v hv hV
  have EQ : Complex.exp (L v-L t)=G v := by
    rw [Complex.exp_sub,hV,hExp.eq_of_nhds]
  have H := Complex.log_exp hv.1 hv.2.le
  rw [EQ] at H
  rw [H,sub_add_cancel]

theorem eventually_thetaCanonicalLog_time_hasDerivAt_of_RR (T c : ℝ) (hc : 0<c) :
    ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
        ∀ w : ℂ, c ≤ |w.im| → ∀ t ∈ Ioc (0:ℝ) T,
          HasDerivAt (fun v => thetaMellinCanonicalLog q v w)
            (thetaMellinSymbol_logTimeSlope q t ((criticalWindowRadius q:ℂ)*w)) t := by
  obtain ⟨D,hD,HD⟩ := eventually_thetaMellinCanonicalLog_of_RR (T+1) c hc 0
  filter_upwards [HD,eventually_thetaMellinCanonicalLog_continuousOn_time_of_RR (T+1) c hc,
    eventually_criticalFloor_bounds] with q HQ HCont HF r hr hRR w hw t ht
  let L (v : ℝ) := thetaMellinCanonicalLog q v w
  let z := (criticalWindowRadius q:ℂ)*w
  let F (v : ℝ) := frozenThetaInverseSymbol (Finset.range (q+1)) q v z
  have hN : Ioc (0:ℝ) (T+1) ∈ 𝓝 t :=
    mem_of_superset (Ioo_mem_nhds ht.1 (by linarith only [ht.2])) Ioo_subset_Ioc_self
  have ht' : t ∈ Ioc (0:ℝ) (T+1) := ⟨ht.1, by linarith only [ht.2]⟩
  have hContinuous : ContinuousAt L t := ((HCont r hr hRR w hw) t ht').continuousAt hN
  have hExp : (fun v => Complex.exp (L v)) =ᶠ[𝓝 t] F := by
    filter_upwards [hN] with v hv
    exact (HQ r hr hRR v hv w hw).1
  have ha₀ : (criticalWindowRadius q:ℂ) ≠ 0 := by exact_mod_cast
    (show criticalWindowRadius q ≠ 0 from (zero_lt_one.trans_le HF.2.2.1).ne')
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (hc.trans_le (hw.trans (abs_im_le_norm _)))
  have hz₀ : z ≠ 0 := mul_ne_zero ha₀ hw₀
  have hq : 1 ≤ q := by
    by_contra! HH
    have E : q=0 := by omega
    have H := HF.1
    norm_num [E] at H
  have hJ : DifferentiableAt ℝ (fun v => (thetaJacobi q v).charpoly.eval z) t := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
    exact (thetaJacobi_charpoly_time_hasDerivAt_of_RR hRR (by omega) ht.1 z).differentiableAt
  have hF : DifferentiableAt ℝ F t := by
    apply (hJ.div_const (z^q)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht.1] with v hv
    rw [thetaJacobi_charpoly_eval_eq_full_mellin_symbol_of_RR hRR (by omega) hv hz₀]
    change F v=z^q*F v/z^q
    rw [mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hz₀)]
  exact hasDerivAt_log_of_continuous_of_exp hContinuous hExp hF

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.hasDerivAt_log_of_continuous_of_exp
#print axioms Nuttall.LimitTwo.eventually_thetaCanonicalLog_time_hasDerivAt_of_RR
