import Nuttall.LimitTwoMellinSaddleNormalization

/-! All remote pieces of the exact Mellin contour have a common
uniform exponential saving, including the two moving joins. -/
namespace Nuttall.LimitTwo

open Complex Set Filter MeasureTheory Metric
open scoped Topology Interval ComplexConjugate

private theorem mellinSaddleHeight_gt_two : 2<mellinSaddleHeight := by
  unfold mellinSaddleHeight
  apply (lt_div_iff₀ Real.pi_pos).mpr
  linarith only [Real.pi_lt_four]

private theorem mul_exp_phase_gap_mono {C P a S κ κ' : ℝ} (hC : 0≤C)
    (ha : 0≤a) (hk : κ≤κ') :
    C*Real.exp (P+a*(S-κ'))≤C*Real.exp (P+a*(S-κ)) := by
  gcongr

private theorem norm_join_errors_le (v u l : ℂ) :
    ‖v+Complex.I⁻¹*(u-l)‖≤‖v‖+‖u‖+‖l‖ := by
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_inv,Complex.norm_I,inv_one,one_mul]
  have H := norm_sub_le u l
  linarith only [H]

private theorem norm_paired_errors_le (e d : ℂ) :
    ‖conj e+e+Complex.I⁻¹*d‖≤2*‖e‖+‖d‖ := by
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_inv,Complex.norm_I,inv_one,one_mul]
  have H := norm_add_le (conj e) e
  rw [Complex.norm_conj] at H
  linarith only [H]

/-- Actual frozen integral, normalized to the z measure. The two
stationary segments are exact complex conjugates. The error is
estimated in absolute value without cancellation. -/
theorem eventually_mellinSaddle_decomposition_of_RR (T : ℝ) {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤mellinSaddleHeight/8) :
    ∃ b d C κ : ℝ, 0<b ∧ 0<d ∧ 0<C ∧ 0<κ ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T, ∀ Z > (0:ℝ),
          let a := criticalWindowRadius q
          let x := mellinModePhaseCoordinate a Z t
          |x|≤d → ∀ w∈closedBall mellinBaseUpperSaddle d,
          let σ := -((a:ℝ)*b)/2
          let V := mellinSaddleFactor q t x w*mellinSaddleLocalIntegral q t x w δ
          ∃ E : ℂ,
            (∫ y : ℝ, frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((σ:ℂ)+(y:ℂ)*Complex.I)) =
              (a:ℝ) • (conj V+V+E) ∧
            ‖E‖≤C*Real.exp (((a:ℝ)+3/2)*Real.log (a:ℝ)+t+
              (a:ℝ)*((mellinBasePhase mellinBaseUpperSaddle 0).re-κ)) := by
  have hY := mellinSaddleHeight_pos
  have hδY : δ<mellinSaddleHeight := by linarith only [hδ',hY]
  obtain ⟨b,CD,hb,hb',hCD,HD⟩ := eventually_frozenMellin_square_detour_of_RR T 1 zero_le_one
  obtain ⟨CA,κA,hCA,hκA,HA⟩ := eventually_frozenMellin_positive_axial_subset_of_RR T b 1 (δ/2)
    hb (half_pos hδ) (by linarith only [hδY,hδ])
  obtain ⟨dp,CP,κP,hdp,hCP,hκP,HP⟩ := eventually_frozenMellin_horizontal_connector_of_RR T hδ.ne'
    (by linarith only [hδ,hY])
  obtain ⟨dn,CN,κN,hdn,hCN,hκN,HN⟩ := eventually_frozenMellin_horizontal_connector_of_RR T
    (neg_ne_zero.mpr hδ.ne') (by linarith only [hδY])
  let d := min (δ/2) (min 1 (min dp dn))
  let κ := min (1/2) (min κA (min κP κN))
  let C := 2*(CA+CP+CN)+CD
  have hd : 0<d := lt_min (half_pos hδ) (lt_min zero_lt_one (lt_min hdp hdn))
  have hκ : 0<κ := lt_min (by norm_num) (lt_min hκA (lt_min hκP hκN))
  have hC : 0<C := by unfold C; positivity
  have hdδ : d≤δ/2 := min_le_left ..
  have hd1 : d≤1 := (min_le_right ..).trans (min_le_left ..)
  have hdp' : d≤dp := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hdn' : d≤dn := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  have hκD : κ≤1/2 := min_le_left ..
  have hκA' : κ≤κA := (min_le_right ..).trans (min_le_left ..)
  have hκP' : κ≤κP := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hκN' : κ≤κN := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨b,d,C,κ,hb,hd,hC,hκ,?_⟩
  filter_upwards [HD,HA,HP,HN,eventually_criticalFloor_bounds,
    eventually_mellinSaddleVerticalSegment_eq_factor_mul_of_RR T]
    with q HDq HAq HPq HNq HF HQ r hr hRR t ht Z hZ a x hx w hw σ V
  let F := fun z => frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*z)
  let U := Ioi b \ Ioc (w.im-δ) (w.im+δ)
  let P := ((a:ℝ)+3/2)*Real.log (a:ℝ)+t
  let S₀ := (mellinBasePhase mellinBaseUpperSaddle 0).re
  let B := Real.exp (P+(a:ℝ)*(S₀-κ))
  let E_A := ∫ y in U, F ((y:ℂ)*Complex.I)
  let E_N := mellinHorizontal F 0 w.re (w.im-δ)
  let E_P := mellinHorizontal F 0 w.re (w.im+δ)
  let E := E_A+Complex.I⁻¹*(E_N-E_P)
  let D := squareDetourIntegral F b
  have ha : 0<a := zero_lt_one.trans_le HF.2.2.1
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have hAb : 0<(a:ℝ)*b := mul_pos haR hb
  have hS : σ<0 := by unfold σ; linarith only [hAb]
  have hL : -(a:ℝ)*b<σ := by unfold σ; linarith only [hAb]
  have hW : ‖w-mellinBaseUpperSaddle‖≤d := by simpa [mem_closedBall,dist_eq_norm] using hw
  have hWi : |w.im-mellinSaddleHeight|≤d := by
    simpa only [Complex.sub_im,mellinBaseUpperSaddle_im] using (Complex.abs_im_le_norm _).trans hW
  have hW₈ : w∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/8) :=
    closedBall_subset_closedBall (by linarith only [hdδ,hδ',hδ]) hw
  have hbw : b≤w.im-δ := by
    linarith only [(abs_le.mp hWi).1,hdδ,hδ',hb',mellinSaddleHeight_gt_two]
  have hUm : MeasurableSet U := measurableSet_Ioi.diff measurableSet_Ioc
  have hUsub : U⊆{y : ℝ | b≤y ∧ δ/2≤|y-mellinSaddleHeight|} := by
    intro y hy
    have hy' : b<y := hy.1
    have H : ¬(w.im-δ<y ∧ y≤w.im+δ) := hy.2
    refine ⟨hy'.le,?_⟩
    by_cases K : y≤w.im-δ
    · linarith only [K,hdδ,(abs_le.mp hWi).2,neg_le_abs (y-mellinSaddleHeight)]
    · have J : w.im+δ<y := lt_of_not_ge (fun J => H ⟨lt_of_not_ge K,J⟩)
      linarith only [J,hdδ,(abs_le.mp hWi).1,le_abs_self (y-mellinSaddleHeight)]
  have H_A : ‖E_A‖≤CA*B :=
    (HAq r hr hRR t ht Z hZ (hx.trans hd1) U hUm hUsub).trans
      (mul_exp_phase_gap_mono hCA.le haR.le hκA')
  have H_N : ‖E_N‖≤CN*B := by
    have H := HNq r hr hRR t ht Z hZ (hx.trans hdn') w (closedBall_subset_closedBall hdn' hw)
    rw [← sub_eq_add_neg] at H
    exact H.trans (mul_exp_phase_gap_mono hCN.le haR.le hκN')
  have H_P : ‖E_P‖≤CP*B :=
    (HPq r hr hRR t ht Z hZ (hx.trans hdp') w (closedBall_subset_closedBall hdp' hw)).trans
      (mul_exp_phase_gap_mono hCP.le haR.le hκP')
  have H_D : ‖D‖≤CD*B :=
    (HDq r hr hRR t ht Z hZ (hx.trans hd1)).trans (mul_exp_phase_gap_mono hCD.le haR.le hκD)
  have H_E := norm_join_errors_le E_A E_N E_P
  have Hω := norm_paired_errors_le E D
  refine ⟨conj E+E+Complex.I⁻¹*D,?_,?_⟩
  · have HLine := frozenMellin_line_eq_scaled_upper_and_detour (S:=Finset.range (q+1))
      (q:=q) (t:=t) ha hZ hb hS hL
    have HUp := scaled_upper_ray_eq_saddle_and_errors (S:=Finset.range (q+1))
      (q:=q) (t:=t) (w:=w) ha hZ hb hδ hbw
    change (∫ y in Ioi b, F ((y:ℂ)*Complex.I)) = mellinSaddleVerticalSegment F w δ+E at HUp
    rw [HQ r hr hRR t ht Z hZ δ hδ hδ' w hW₈] at HUp
    change (∫ y in Ioi b, F ((y:ℂ)*Complex.I)) = V+E at HUp
    change _ = (a:ℝ) • (conj (∫ y in Ioi b, F ((y:ℂ)*Complex.I))+
      (∫ y in Ioi b, F ((y:ℂ)*Complex.I))+Complex.I⁻¹*D) at HLine
    rw [HLine,HUp,map_add]
    congr 1
    abel
  · change ‖conj E+E+Complex.I⁻¹*D‖≤C*B
    unfold C
    change ‖E‖≤‖E_A‖+‖E_N‖+‖E_P‖ at H_E
    linarith only [H_A,H_N,H_P,H_D,H_E,Hω]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_mellinSaddle_decomposition_of_RR
