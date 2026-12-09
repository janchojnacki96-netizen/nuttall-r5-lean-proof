import Nuttall.LimitTwoMellinAxialStationary
import Nuttall.LimitTwoJacobiCanonicalTime

/-! Uniform small time variation of the true spectral derivative.
Rather than asserting that mixed derivatives commute, apply Cauchy's
estimate to the time *difference* of the exact branch. -/
namespace Nuttall.LimitTwo

open Complex Set Filter Metric
open scoped Topology

theorem eventually_thetaMellinCanonicalLog_deriv_time_lipschitz_of_RR (T c : ℝ) (hc : 0<c) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ w : ℂ, c≤|w.im| → ∀ s∈Ioc (0:ℝ) T, ∀ t∈Ioc (0:ℝ) T,
        ‖deriv (thetaMellinCanonicalLog q t) w-deriv (thetaMellinCanonicalLog q s) w‖ ≤
          C*(criticalWindowRadius q:ℝ)/Real.log q*|t-s| := by
  let d := c/2
  have hd : 0<d := half_pos hc
  obtain ⟨D,hD,HD⟩ := eventually_thetaMellinSymbol_mixedSlope_le_of_RR T d hd 0
  let C := D/d
  have hC : 0<C := div_pos hD hd
  refine ⟨C,hC,?_⟩
  filter_upwards [HD,eventually_thetaCanonicalLog_time_hasDerivAt_of_RR T d hd,
    eventually_thetaJacobiRootStrip_scaled_of_RR T d hd,eventually_criticalFloor_bounds]
    with q HQ Htime Hstrip HF r hr hRR w hw s hs t ht
  let a := criticalWindowRadius q
  let B := D*(a:ℝ)/Real.log (q:ℝ)
  let g (z : ℂ) := thetaMellinCanonicalLog q t z-thetaMellinCanonicalLog q s z
  have ha : 0<(a:ℝ) := by exact_mod_cast (show 0<criticalWindowRadius q from
    zero_lt_one.trans_le HF.2.2.1)
  have hGeo (z : ℂ) (hz : z∈closedBall w d) : d≤|z.im| := by
    have H : |w.im-z.im|≤d := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm,dist_comm]; exact hz)
    have HW : |w.im|≤|z.im|+d := by
      have H' := abs_add_le z.im (w.im-z.im)
      rw [show z.im+(w.im-z.im)=w.im by ring] at H'
      linarith only [H',H]
    unfold d at *
    linarith only [HW,hw]
  have hDlog (v : ℝ) (hv : v∈Ioc (0:ℝ) T) (z : ℂ) (hz : z∈closedBall w d) :
      DifferentiableAt ℂ (thetaMellinCanonicalLog q v) z :=
    (analyticAt_rootStripLog_of_margin _ ha hd (hGeo z hz)
      (Hstrip r hr hRR v hv)).differentiableAt
  have hTime (z : ℂ) (hz : z∈closedBall w d) (v : ℝ) (hv : v∈Ioc (0:ℝ) T) :
      HasDerivAt (fun v => thetaMellinCanonicalLog q v z)
        (thetaMellinSymbol_logTimeSlope q v ((a:ℂ)*z)) v ∧
      ‖thetaMellinSymbol_logTimeSlope q v ((a:ℂ)*z)‖≤B := by
    refine ⟨Htime r hr hRR z (hGeo z hz) v hv,?_⟩
    simpa only [iteratedDeriv_zero] using HQ r hr hRR v hv z (hGeo z hz)
  have Hdiff : DifferentiableOn ℂ g (closedBall w d) := by
    intro z hz
    exact ((hDlog t ht z hz).sub (hDlog s hs z hz)).differentiableWithinAt
  have Hbound (z : ℂ) (hz : z∈sphere w d) : ‖g z‖≤B*|t-s| := by
    have hsphere := sphere_subset_closedBall hz
    have H₁ (v : ℝ) (hv : v∈Ioc (0:ℝ) T) :
        HasDerivWithinAt (fun v => thetaMellinCanonicalLog q v z)
          (thetaMellinSymbol_logTimeSlope q v ((a:ℂ)*z)) (Ioc (0:ℝ) T) v :=
      (hTime z hsphere v hv).1.hasDerivWithinAt
    exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le H₁
      (fun v hv => (hTime z hsphere v hv).2) (convex_Ioc ..) hs ht).trans_eq (by rw [Real.norm_eq_abs])
  have HS := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hd
    (show DiffContOnCl ℂ g (ball w d) from (by rw [← closure_ball w hd.ne'] at Hdiff; exact Hdiff.diffContOnCl)) Hbound
  have Hdg : deriv g w=deriv (thetaMellinCanonicalLog q t) w-deriv (thetaMellinCanonicalLog q s) w :=
    ((hDlog t ht w (mem_closedBall_self hd.le)).hasDerivAt.sub
      (hDlog s hs w (mem_closedBall_self hd.le)).hasDerivAt).deriv
  rw [iteratedDeriv_one,Hdg] at HS
  change _≤C*(a:ℝ)/Real.log (q:ℝ)*|t-s|
  simp only [Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at HS
  refine HS.trans_eq ?_
  unfold C B
  ring

/-- The actual spectral saddle equation varies by (O(1/log q))
in time, uniformly on any fixed region separated from the real axis.
This weakens the manuscript's sharper rate but tends to zero and
does not pin the saddle to a fixed time. -/
theorem eventually_mellinPerturbedPhaseZ_time_lipschitz_of_RR (T c : ℝ) (hc : 0<c) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ w : ℂ, c≤|w.im| → ∀ x : ℝ, ∀ s∈Ioc (0:ℝ) T, ∀ t∈Ioc (0:ℝ) T,
        ‖mellinPerturbedPhaseZ q t x w-mellinPerturbedPhaseZ q s x w‖ ≤
          C/Real.log q*|t-s| := by
  obtain ⟨C,hC,H⟩ := eventually_thetaMellinCanonicalLog_deriv_time_lipschitz_of_RR T c hc
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_criticalFloor_bounds] with q HQ HF r hr hRR w hw x s hs t ht
  let a := criticalWindowRadius q
  have ha : 0<(a:ℝ) := by exact_mod_cast (show 0<criticalWindowRadius q from
    zero_lt_one.trans_le HF.2.2.1)
  unfold mellinPerturbedPhaseZ
  rw [add_sub_add_left_eq_sub,← sub_div,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ ha).mpr
  refine (HQ r hr hRR w hw s hs t ht).trans_eq ?_
  change C*(a:ℝ)/Real.log (q:ℝ)*|t-s| = C/Real.log (q:ℝ) * |t-s| * (a:ℝ)
  ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_mellinPerturbedPhaseZ_time_lipschitz_of_RR
