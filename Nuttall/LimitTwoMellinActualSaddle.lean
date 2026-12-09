import Nuttall.LimitTwoMellinSaddleContraction

/-! Quantitative existence of the genuine upper saddle in (11.2),
using only the proven canonical Mellin symbol controls. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric
open scoped Topology

noncomputable def mellinPerturbedPhaseZ (q : ℕ) (t x : ℝ) (z : ℂ) : ℂ :=
  mellinBasePhaseZ z x+deriv (thetaMellinCanonicalLog q t) z/(criticalWindowRadius q:ℂ)


noncomputable def mellinPerturbedPhase (q : ℕ) (t x : ℝ) (z : ℂ) : ℂ :=
  mellinBasePhase z x+
    (thetaMellinCanonicalLog q t z-thetaMellinCanonicalLog q t mellinBaseUpperSaddle)/(criticalWindowRadius q:ℂ)

theorem hasDerivAt_mellinPerturbedPhase {q : ℕ} {t x c : ℝ} (hc : 0<c)
    (ha : 0 < (criticalWindowRadius q:ℝ)) {z : ℂ} (hz : c ≤ |z.im|)
    (HS : ∀ ρ ∈ (thetaJacobi q t).charpoly.roots, |ρ.im| ≤ (criticalWindowRadius q:ℝ)*c/2) :
    HasDerivAt (mellinPerturbedPhase q t x) (mellinPerturbedPhaseZ q t x z) z := by
  have hI : z.im ≠ 0 := abs_pos.mp (hc.trans_le hz)
  have H := hasDerivAt_rootStripLog (thetaJacobi q t).charpoly.roots ha hc hz HS
  have H' : DifferentiableAt ℂ (thetaMellinCanonicalLog q t) z := H.differentiableAt
  have HD := (H'.hasDerivAt.sub_const (thetaMellinCanonicalLog q t mellinBaseUpperSaddle)).div_const
    (criticalWindowRadius q:ℂ)
  exact (mellinBasePhase_hasDerivAt hI x).add HD

private theorem differentiableAt_deriv_rootStripLog (s : Multiset ℂ) {a c : ℝ}
    (ha : 0<a) (hc : 0<c) (HS : ∀ ρ ∈ s, |ρ.im| ≤ a*c/4)
    {w : ℂ} (hw : c ≤ |w.im|) :
    DifferentiableAt ℂ (deriv (rootStripLog s a)) w := by
  let U : Set ℂ := {v | c/2 ≤ |v.im|}
  have Hm : U ∈ 𝓝 w := by
    have Hb : Ioi (c/2) ∈ 𝓝 |w.im| := Ioi_mem_nhds (by linarith only [hc,hw])
    have HC : ContinuousAt (fun v : ℂ => |v.im|) w := (continuous_abs.comp continuous_im).continuousAt
    exact mem_of_superset (HC.preimage_mem_nhds Hb) fun v hv =>
      show c/2 ≤ |v.im| from le_of_lt hv
  have HS' : ∀ ρ ∈ s, |ρ.im| ≤ a*(c/2)/2 := by
    convert HS using 2 <;> ring
  have EQ : deriv (rootStripLog s a) =ᶠ[𝓝 w] rootStripSlope s a := by
    filter_upwards [Hm] with v hv
    exact (hasDerivAt_rootStripLog s ha (half_pos hc) hv HS').deriv
  exact (((rootStripSlope_differentiableOn s ha (half_pos hc) HS') w
    (show w∈U by exact (half_le_self hc.le).trans hw)).differentiableAt Hm).congr_of_eventuallyEq EQ

private theorem mellinHessian_center_ne_zero : mellinBasePhaseZZ mellinBaseUpperSaddle ≠ 0 := by
  rw [mellinBasePhaseZZ_at_upperSaddle]
  intro E
  have H := congrArg Complex.im E
  simp [Complex.add_im,Complex.mul_im,pow_two] at H

private theorem continuousAt_mellinBasePhaseZZ_center :
    ContinuousAt mellinBasePhaseZZ mellinBaseUpperSaddle := by
  have H : mellinBaseUpperSaddle ≠ 0 := by
    intro E
    have Hb := mellinBaseUpperSaddle_im
    simp [E] at Hb
    exact mellinSaddleHeight_pos.ne' Hb.symm
  unfold mellinBasePhaseZZ
  exact (((continuousAt_id.inv₀ H).pow 2).neg).sub ((continuousAt_id.inv₀ H).div_const 4)

/-- The upper saddle is a genuine zero of the derivative of the
Mellin phase with the full theta amplitude. It is unique in the
same fixed disk for all small real x and compact physical times.
The displacement bound keeps both the x and theta perturbations. -/
theorem eventually_mellinActualUpperSaddle_existsUnique_of_RR (T : ℝ) :
    ∃ R η D : ℝ, 0 < R ∧ 0 < η ∧ 0 < D ∧
      ∀ᶠ q : ℕ in atTop,
        ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
          ∀ t ∈ Ioc (0:ℝ) T, ∀ x : ℝ, |x| ≤ η →
            ∃ z : ℂ, z ∈ closedBall mellinBaseUpperSaddle R ∧ mellinPerturbedPhaseZ q t x z=0 ∧
              ‖z-mellinBaseUpperSaddle‖ ≤ D*(|x|+thetaJacobiRootMass q t/(criticalWindowRadius q:ℝ)) ∧
              ∀ y ∈ closedBall mellinBaseUpperSaddle R, mellinPerturbedPhaseZ q t x y=0 → y=z := by
  let w := mellinBaseUpperSaddle
  let d := mellinBasePhaseZZ w
  let c := mellinSaddleHeight/2
  have hc : 0 < c := half_pos mellinSaddleHeight_pos
  have hd : d≠0 := mellinHessian_center_ne_zero
  have hdN : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hW : w.im=mellinSaddleHeight := mellinBaseUpperSaddle_im
  have Hcont : ContinuousAt (fun z : ℂ => ‖1-mellinBasePhaseZZ z/d‖) w :=
    (continuousAt_const.sub (continuousAt_mellinBasePhaseZZ_center.div_const _)).norm
  have hCenter : ‖1-mellinBasePhaseZZ w/d‖=0 := by change ‖1-d/d‖=0; simp [hd]
  have hNhd : {z : ℂ | ‖1-mellinBasePhaseZZ z/d‖ < 1/4} ∈ 𝓝 w := by
    change (fun z : ℂ => ‖1-mellinBasePhaseZZ z/d‖) ⁻¹' Iio (1/4:ℝ) ∈ 𝓝 w
    apply Hcont.preimage_mem_nhds
    rw [hCenter]
    exact Iio_mem_nhds (by norm_num)
  obtain ⟨R₀,hR₀,hBall₀⟩ := Metric.mem_nhds_iff.mp hNhd
  let R := min (R₀/2) (c/2)
  have hR : 0 < R := lt_min (half_pos hR₀) (half_pos hc)
  have hcBall (z : ℂ) (hz : z ∈ closedBall w R) : c ≤ |z.im| := by
    have hIm : |w.im-z.im| ≤ R := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm,dist_comm]; exact hz)
    have H := le_trans (le_abs_self (w.im-z.im)) (hIm.trans (min_le_right _ _))
    rw [hW] at H
    have E : mellinSaddleHeight = 2*c := by unfold c; ring
    linarith only [H,hc,E,le_abs_self z.im]
  have hL (z : ℂ) (hz : z ∈ closedBall w R) : ‖1-mellinBasePhaseZZ z/d‖ ≤ 1/4 := by
    apply le_of_lt
    exact hBall₀ (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hR₀))))
  obtain ⟨D₀,hD₀,H₀⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 0
  obtain ⟨D₁,hD₁,H₁⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 1
  let η := R*‖d‖
  let ε := min (R*‖d‖/(4*D₀)) (‖d‖/(4*D₁))
  have hη : 0 < η := mul_pos hR hdN
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let D := (2/‖d‖)*max (1/4) D₀
  have hD : 0 < D := mul_pos (by positivity) ((by norm_num : (0:ℝ)<1/4).trans_le (le_max_left _ _))
  refine ⟨R,η,D,hR,hη,hD,?_⟩
  filter_upwards [H₀,H₁,eventually_thetaJacobiRootMass_le_of_RR T ε hε,
    eventually_thetaJacobiRootStrip_scaled_of_RR T c hc,eventually_criticalFloor_bounds]
    with q HH₀ HH₁ HM HS HF r hr hRR t ht x hx
  let a : ℝ := criticalWindowRadius q
  let f := mellinPerturbedPhaseZ q t x
  let f' (z : ℂ) := mellinBasePhaseZZ z + iteratedDeriv 2 (thetaMellinCanonicalLog q t) z/(a:ℂ)
  let m := thetaJacobiRootMass q t
  have ha : 0 < a := by
    change 0 < (criticalWindowRadius q:ℝ)
    exact_mod_cast (show 0<criticalWindowRadius q from zero_lt_one.trans_le HF.2.2.1)
  have hmass : m/a ≤ ε := (div_le_iff₀ ha).mpr (HM r hr hRR t ht)
  have hnonneg : 0 ≤ m := by
    unfold m thetaJacobiRootMass
    apply Multiset.sum_nonneg
    intro v hv
    obtain ⟨ρ,_,rfl⟩ := Multiset.mem_map.mp hv
    exact le_min (by norm_num) (div_nonneg (norm_nonneg _) ha.le)
  have H0 (z : ℂ) (hz : z ∈ closedBall w R) :
      ‖deriv (thetaMellinCanonicalLog q t) z/(a:ℂ)‖ ≤ D₀*(m/a) := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    have H := (HH₀ r hr hRR t ht z (hcBall z hz)).2
    rw [show (0+1:ℕ)=1 by norm_num,iteratedDeriv_one] at H
    exact (div_le_div_of_nonneg_right H ha.le).trans_eq (by ring)
  have H1 (z : ℂ) (hz : z ∈ closedBall w R) :
      ‖iteratedDeriv 2 (thetaMellinCanonicalLog q t) z/(a:ℂ)‖ ≤ D₁*(m/a) := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact (div_le_div_of_nonneg_right (HH₁ r hr hRR t ht z (hcBall z hz)).2 ha.le).trans_eq (by ring)
  have hDiff (z : ℂ) (hz : z ∈ closedBall w R) : HasDerivAt f (f' z) z := by
    have hIm : z.im ≠ 0 := abs_pos.mp (hc.trans_le (hcBall z hz))
    have H := differentiableAt_deriv_rootStripLog (thetaJacobi q t).charpoly.roots ha hc
      (HS r hr hRR t ht) (hcBall z hz)
    have H' : DifferentiableAt ℂ (deriv (thetaMellinCanonicalLog q t)) z := H
    have E : iteratedDeriv 2 (thetaMellinCanonicalLog q t) z =
        deriv (deriv (thetaMellinCanonicalLog q t)) z := by
      rw [show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ',iteratedDeriv_one]
    unfold f f' mellinPerturbedPhaseZ
    rw [E]
    exact (mellinBasePhaseZ_hasDerivAt hIm x).add (H'.hasDerivAt.div_const _)
  have hSmall1 : D₁*(m/a) ≤ ‖d‖/4 := by
    have HE : m/a ≤ ‖d‖/(4*D₁) := hmass.trans (min_le_right ..)
    have H := (le_div_iff₀ (mul_pos (by norm_num) hD₁)).mp HE
    linarith only [H]
  have hP (z : ℂ) (hz : z ∈ closedBall w R) : ‖1-f' z/d‖ ≤ 1/2 := by
    let V := iteratedDeriv 2 (thetaMellinCanonicalLog q t) z/(a:ℂ)
    change ‖1-(mellinBasePhaseZZ z+V)/d‖ ≤ _
    rw [add_div,sub_add_eq_sub_sub]
    calc
      _ ≤ ‖1-mellinBasePhaseZZ z/d‖+‖V/d‖ := norm_sub_le _ _
      _ ≤ 1/4+1/4 := add_le_add (hL z hz) (by
        rw [norm_div]
        apply (div_le_iff₀ hdN).mpr
        exact ((H1 z hz).trans hSmall1).trans_eq (by ring))
      _ = _ := by norm_num
  have hWball : w ∈ closedBall w R := mem_closedBall_self hR.le
  have hFx : mellinBasePhaseZ w x = (x:ℂ)/4 := by
    have H := mellinBasePhaseZ_at_upperSaddle
    change mellinBasePhaseZ w 0 = 0 at H
    unfold mellinBasePhaseZ at H ⊢
    simp only [Complex.ofReal_zero,zero_div,add_zero] at H
    rw [H,zero_add]
  have hResFine : ‖f w‖ ≤ |x|/4+D₀*(m/a) := by
    unfold f mellinPerturbedPhaseZ
    rw [hFx]
    refine (norm_add_le _ _).trans (add_le_add ?_ (H0 w hWball))
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
    norm_num
  have hSmall0 : D₀*(m/a) ≤ R*‖d‖/4 := by
    have HE : m/a ≤ R*‖d‖/(4*D₀) := hmass.trans (min_le_left ..)
    have H := (le_div_iff₀ (mul_pos (by norm_num) hD₀)).mp HE
    linarith only [H]
  have hRes : ‖f w/d‖ ≤ R/2 := by
    rw [norm_div]
    exact (div_le_iff₀ hdN).mpr (by change |x| ≤ R*‖d‖ at hx; linarith only [hResFine,hSmall0,hx])
  obtain ⟨z,hz,hF,hDis,hU⟩ := exists_unique_zero_on_closedBall_of_div_deriv_close hd hR hDiff hP hRes
  refine ⟨z,hz,hF,?_,hU⟩
  rw [norm_div] at hDis
  apply hDis.trans
  have HN : 0 ≤ m/a := div_nonneg hnonneg ha.le
  calc
    _ ≤ 2*((|x|/4+D₀*(m/a))/‖d‖) := by gcongr
    _ = (2/‖d‖)*((1/4)*|x|+D₀*(m/a)) := by ring
    _ ≤ (2/‖d‖)*(max (1/4) D₀*|x|+max (1/4) D₀*(m/a)) := by
      gcongr
      exact le_max_left ..
      exact le_max_right ..
    _ = _ := by unfold D; ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_mellinActualUpperSaddle_existsUnique_of_RR
