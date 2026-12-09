import Nuttall.LimitTwoMellinPhaseFactor

/-! Uniform second and third derivatives near the actual upper
saddle; these are the next inputs for local Gaussian integration. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric
open scoped Topology ContDiff

theorem analyticAt_mellinBasePhase_of_im {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    AnalyticAt ℂ (fun z => mellinBasePhase z x) z := by
  have HE : DifferentiableOn ℂ (fun z => mellinBasePhase z x) {z : ℂ | z.im≠0} :=
    fun z h => (mellinBasePhase_hasDerivAt h x).differentiableAt.differentiableWithinAt
  have hOpen : IsOpen {z : ℂ | z.im≠0} :=
    (isOpen_ne_fun continuous_im continuous_const)
  exact HE.analyticOnNhd hOpen z hz

theorem analyticAt_rootStripLog_of_margin (s : Multiset ℂ) {a c : ℝ} (ha : 0<a)
    (hc : 0<c) {z : ℂ} (hz : c≤|z.im|) (HS : ∀ ρ ∈ s, |ρ.im|≤a*c/4) :
    AnalyticAt ℂ (rootStripLog s a) z := by
  let S : Set ℂ := {w | c/2 < |w.im|}
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_abs.comp continuous_im)
  have Hdiff : DifferentiableOn ℂ (rootStripLog s a) S := by
    intro w hw
    have hw' : c/2 < |w.im| := hw
    have HS' : ∀ ρ ∈ s, |ρ.im| ≤ a*(c/2)/2 := by
      simpa only [show a*(c/2)/2=a*c/4 by ring] using HS
    exact (hasDerivAt_rootStripLog s ha (half_pos hc) hw'.le HS').differentiableAt.differentiableWithinAt
  exact (Hdiff.analyticOnNhd hS) z ((half_lt_self hc).trans_le hz)


theorem analyticAt_mellinPerturbedPhase_of_margin {q : ℕ} {t x c : ℝ} (hc : 0<c)
    (ha : 0<(criticalWindowRadius q:ℝ)) {z : ℂ} (hz : c≤|z.im|)
    (HS : ∀ ρ ∈ (thetaJacobi q t).charpoly.roots, |ρ.im| ≤ (criticalWindowRadius q:ℝ)*c/4) :
    AnalyticAt ℂ (mellinPerturbedPhase q t x) z := by
  have HB := analyticAt_mellinBasePhase_of_im (abs_pos.mp (hc.trans_le hz)) x
  have HL : AnalyticAt ℂ (thetaMellinCanonicalLog q t) z :=
    analyticAt_rootStripLog_of_margin _ ha hc hz HS
  have HC : AnalyticAt ℂ (fun _ : ℂ => thetaMellinCanonicalLog q t mellinBaseUpperSaddle) z :=
    analyticAt_const
  exact HB.add (HL.sub HC).div_const

theorem iteratedDeriv_mellinPerturbedPhase {q : ℕ} {t x c : ℝ} (hc : 0<c)
    (ha : 0<(criticalWindowRadius q:ℝ)) {z : ℂ} (hz : c≤|z.im|)
    (HS : ∀ ρ ∈ (thetaJacobi q t).charpoly.roots, |ρ.im| ≤ (criticalWindowRadius q:ℝ)*c/4)
    {k : ℕ} (hk : 0<k) :
    iteratedDeriv k (mellinPerturbedPhase q t x) z =
      iteratedDeriv k (fun z => mellinBasePhase z x) z+
        iteratedDeriv k (thetaMellinCanonicalLog q t) z/(criticalWindowRadius q:ℂ) := by
  have HB : ContDiffAt ℂ k (fun z => mellinBasePhase z x) z :=
    (analyticAt_mellinBasePhase_of_im (abs_pos.mp (hc.trans_le hz)) x).contDiffAt
  have HL : ContDiffAt ℂ k (thetaMellinCanonicalLog q t) z :=
    (analyticAt_rootStripLog_of_margin _ ha hc hz HS).contDiffAt
  have He := HL.sub (contDiffAt_const (c:=thetaMellinCanonicalLog q t mellinBaseUpperSaddle))
  have HN := He.div_const (criticalWindowRadius q:ℂ)
  unfold mellinPerturbedPhase
  rw [iteratedDeriv_fun_add HB HN,iteratedDeriv_div_const,iteratedDeriv_fun_sub HL contDiffAt_const,
    iteratedDeriv_const,ite_eq_right hk.ne',sub_zero]

theorem iteratedDeriv_mellinBasePhase_two {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    iteratedDeriv 2 (fun z => mellinBasePhase z x) z = mellinBasePhaseZZ z := by
  rw [show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ',iteratedDeriv_one]
  have HE : deriv (fun z => mellinBasePhase z x) =ᶠ[𝓝 z] fun w => mellinBasePhaseZ w x := by
    filter_upwards [continuous_im.continuousAt.preimage_mem_nhds
      (show ({0}ᶜ : Set ℝ)∈𝓝 z.im from IsOpen.mem_nhds isClosed_singleton.isOpen_compl hz)] with w hw
    exact (mellinBasePhase_hasDerivAt hw x).deriv
  rw [HE.deriv_eq,(mellinBasePhaseZ_hasDerivAt hz x).deriv]

theorem mellinBasePhaseZZ_hasDerivAt {z : ℂ} (hz : z≠0) :
    HasDerivAt mellinBasePhaseZZ (2*z⁻¹^3+z⁻¹^2/4) z := by
  have HI := (hasDerivAt_id z).inv hz
  have H := (HI.pow 2).neg.sub (HI.div_const 4)
  convert H using 1
  · rfl
  · simp only [id_eq,Pi.inv_apply,div_eq_mul_inv,inv_pow]
    ring

private theorem iteratedDeriv_mellinBasePhase_three {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    iteratedDeriv 3 (fun z => mellinBasePhase z x) z = 2*z⁻¹^3+z⁻¹^2/4 := by
  change iteratedDeriv (2+1) (fun z => mellinBasePhase z x) z = _
  rw [iteratedDeriv_succ]
  have HE : iteratedDeriv 2 (fun z => mellinBasePhase z x) =ᶠ[𝓝 z] mellinBasePhaseZZ := by
    filter_upwards [continuous_im.continuousAt.preimage_mem_nhds
      (show ({0}ᶜ : Set ℝ)∈𝓝 z.im from IsOpen.mem_nhds isClosed_singleton.isOpen_compl hz)] with w hw
    exact iteratedDeriv_mellinBasePhase_two hw x
  rw [HE.deriv_eq,(mellinBasePhaseZZ_hasDerivAt (fun H => hz (by simp [H]))).deriv]

/-- One fixed upper disk has a positive real second derivative and
a uniform third derivative bound for the *actual* perturbed phase.
The bounds hold uniformly in x, physical t, and large q under RR. -/
theorem eventually_mellinPerturbedPhase_curvature_and_third_fixed_of_RR (T : ℝ) :
    ∃ R K : ℝ, 0<R ∧ 0<K ∧
      ∀ᶠ q : ℕ in atTop,
        ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
          ∀ t∈Ioc (0:ℝ) T, ∀ x : ℝ, ∀ z∈closedBall mellinBaseUpperSaddle R,
            Real.pi^2/256 ≤ (iteratedDeriv 2 (mellinPerturbedPhase q t x) z).re ∧
            ‖iteratedDeriv 3 (mellinPerturbedPhase q t x) z‖≤K := by
  let w := mellinBaseUpperSaddle
  let c := mellinSaddleHeight/2
  let d := mellinBasePhaseZZ w
  let κ := Real.pi^2/256
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  have hκ : 0<κ := by unfold κ; positivity [Real.pi_pos]
  have hRe : d.re=4*κ := by
    change (mellinBasePhaseZZ mellinBaseUpperSaddle).re=_
    rw [mellinBasePhaseZZ_at_upperSaddle]
    unfold κ
    simp [pow_two,Complex.add_re,Complex.mul_re]
    ring
  have Hcont : ContinuousAt (fun z : ℂ => (mellinBasePhaseZZ z).re) w := by
    have H0 : w≠0 := by
      intro H
      have HH := mellinBaseUpperSaddle_im
      simp [w,H] at HH
      exact mellinSaddleHeight_pos.ne' HH.symm
    exact continuous_re.continuousAt.comp (mellinBasePhaseZZ_hasDerivAt H0).continuousAt
  have HM : {z : ℂ | 2*κ < (mellinBasePhaseZZ z).re}∈𝓝 w := by
    change (fun z : ℂ => (mellinBasePhaseZZ z).re) ⁻¹' Ioi (2*κ) ∈ 𝓝 w
    apply Hcont.preimage_mem_nhds (Ioi_mem_nhds _)
    change 2*κ<d.re
    rw [hRe]
    linarith only [hκ]
  obtain ⟨R₀,hR₀,HR₀⟩ := Metric.mem_nhds_iff.mp HM
  let R := min (R₀/2) (c/2)
  have hR : 0<R := lt_min (half_pos hR₀) (half_pos hc)
  have HW (z : ℂ) (hz : z∈closedBall w R) : c≤|z.im| := by
    have H : |w.im-z.im|≤R := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm,dist_comm]; exact hz)
    have HE : w.im=2*c := by rw [show w.im=mellinSaddleHeight from mellinBaseUpperSaddle_im]; unfold c; ring
    have HB : w.im-z.im ≤ c/2 := ((le_abs_self _).trans H).trans (min_le_right (R₀/2) (c/2))
    linarith only [HE,HB,le_abs_self z.im,hc]
  obtain ⟨D₂,hD₂,HC₂⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 1
  obtain ⟨D₃,hD₃,HC₃⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 2
  let ε := min (κ/D₂) (1/D₃)
  have hε : 0<ε := lt_min (by positivity) (by positivity)
  let K := 2*c⁻¹^3+c⁻¹^2/4+1
  have hK : 0<K := by unfold K; positivity
  refine ⟨R,K,hR,hK,?_⟩
  filter_upwards [HC₂,HC₃,eventually_thetaJacobiRootMass_le_of_RR T ε hε,
    eventually_thetaJacobiRootStrip_scaled_of_RR T c hc,eventually_criticalFloor_bounds]
    with q HQ₂ HQ₃ HQM HQS HF r hr hRR t ht x z hz
  let a : ℝ := criticalWindowRadius q
  have ha : 0<a := by
    change 0 < (criticalWindowRadius q:ℝ)
    exact_mod_cast (show 0<criticalWindowRadius q from zero_lt_one.trans_le HF.2.2.1)
  have hIm := HW z hz
  have hZi := abs_pos.mp (hc.trans_le hIm)
  have hM : thetaJacobiRootMass q t/a≤ε := (div_le_iff₀ ha).mpr (HQM r hr hRR t ht)
  have B2 := (HQ₂ r hr hRR t ht z hIm).2
  have B3 := (HQ₃ r hr hRR t ht z hIm).2
  have hBound (i : ℕ) (D B : ℝ) (hD : 0<D) (HE : ε≤B/D)
      (H : ‖iteratedDeriv i (thetaMellinCanonicalLog q t) z‖≤D*thetaJacobiRootMass q t) :
      ‖iteratedDeriv i (thetaMellinCanonicalLog q t) z/(a:ℂ)‖≤B := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    refine (div_le_div_of_nonneg_right H ha.le).trans ?_
    rw [mul_div_assoc]
    have H := (le_div_iff₀ hD).mp (hM.trans HE)
    simpa only [mul_comm] using H
  have HB2 : ‖iteratedDeriv 2 (thetaMellinCanonicalLog q t) z/(a:ℂ)‖≤κ :=
    hBound 2 D₂ κ hD₂ (min_le_left ..) B2
  have HB3 : ‖iteratedDeriv 3 (thetaMellinCanonicalLog q t) z/(a:ℂ)‖≤1 :=
    hBound 3 D₃ 1 hD₃ (min_le_right ..) B3
  have hSector := HQS r hr hRR t ht
  constructor
  · rw [iteratedDeriv_mellinPerturbedPhase hc ha hIm hSector (by norm_num),
      iteratedDeriv_mellinBasePhase_two hZi,Complex.add_re]
    have HB : 2*κ≤(mellinBasePhaseZZ z).re :=
      le_of_lt (HR₀ (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hR₀)))))
    have HH := (neg_le_abs (iteratedDeriv 2 (thetaMellinCanonicalLog q t) z/(a:ℂ)).re).trans
      ((Complex.abs_re_le_norm _).trans HB2)
    unfold a at HH
    rw [Complex.ofReal_natCast] at HH
    change κ ≤ _
    linarith only [HB,HH]
  · rw [iteratedDeriv_mellinPerturbedPhase hc ha hIm hSector (by norm_num),iteratedDeriv_mellinBasePhase_three hZi]
    apply (norm_add_le _ _).trans
    apply add_le_add _ HB3
    have hN : c≤‖z‖ := hIm.trans (Complex.abs_im_le_norm _)
    have hI : ‖z⁻¹‖≤c⁻¹ := by rw [norm_inv]; exact (inv_le_inv₀ (hc.trans_le hN) hc).mpr hN
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,norm_div,norm_pow]
    norm_num
    gcongr

/-- Same curvature and third-order bound with an abstract positive lower constant. -/
theorem eventually_mellinPerturbedPhase_curvature_and_third_of_RR (T : ℝ) :
    ∃ R κ K : ℝ, 0<R ∧ 0<κ ∧ 0<K ∧
      ∀ᶠ q : ℕ in atTop,
        ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
          ∀ t∈Ioc (0:ℝ) T, ∀ x : ℝ, ∀ z∈closedBall mellinBaseUpperSaddle R,
            κ ≤ (iteratedDeriv 2 (mellinPerturbedPhase q t x) z).re ∧
            ‖iteratedDeriv 3 (mellinPerturbedPhase q t x) z‖≤K := by
  obtain ⟨R,K,hR,hK,H⟩ := eventually_mellinPerturbedPhase_curvature_and_third_fixed_of_RR T
  exact ⟨R,Real.pi^2/256,K,hR,by positivity [Real.pi_pos],hK,H⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_mellinPerturbedPhase_curvature_and_third_of_RR
