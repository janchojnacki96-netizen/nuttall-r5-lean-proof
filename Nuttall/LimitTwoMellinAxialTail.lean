import Nuttall.LimitTwoMellinAxialAmplitude
import Nuttall.LimitTwoMellinAxialGap
import Nuttall.LimitTwoMellinSymbolOffZero
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Absolute exponential loss of the entire positive imaginary
off-saddle tail for the actual scaled near-mode integrand. -/
namespace Nuttall.LimitTwo

open Complex Filter Set MeasureTheory
open scoped Topology

theorem tendsto_criticalWindowRadius_atTop : Tendsto criticalWindowRadius atTop atTop := by
  have hQ := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hSmall : Tendsto (fun q : ℕ => Real.log (q:ℝ)/(q:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hQ
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_criticalFloor_bounds, eventually_gt_atTop (0:ℕ),
    (tendsto_order.1 hSmall).2 (1/(2*((n:ℝ)+1))) (by positivity)]
    with q HF hq hSmall'
  let a : ℝ := criticalWindowRadius q
  let L := Real.log (q:ℝ)
  let S := criticalLogScale q
  obtain ⟨hL₁,hS₁,ha₁,hqa,_⟩ := HF
  have ha : 0≤a := by unfold a; positivity
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have hSL : S≤L := by
    have hS : S^2 = Real.log L := Real.sq_sqrt (Real.log_nonneg hL₁)
    have H : S≤Real.log L := by
      rw [← hS]
      nlinarith only [mul_nonneg (zero_le_one.trans hS₁) (sub_nonneg.mpr hS₁)]
    exact H.trans (by linarith only [Real.log_le_sub_one_of_pos hL])
  have H := mul_le_mul_of_nonneg_left hSL (show 0≤2*a by positivity)
  have HL : (q:ℝ) ≤ 2*a*L := hqa.trans H
  change L/(q:ℝ)<1/(2*((n:ℝ)+1)) at hSmall'
  have H' := (div_lt_div_iff₀ hq' (by positivity : 0<2*((n:ℝ)+1))).mp hSmall'
  have HA : (n:ℝ)<a := by
    by_contra! hn
    have HN := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : 0≤(2:ℝ))) hL.le
    linarith only [H',HL,HN,hL]
  unfold a at HA
  exact_mod_cast HA.le

private theorem axialWeight_integrable :
    IntegrableOn (fun y : ℝ => (1+y)^2*(y*Real.exp (-(Real.pi/8)*y))) (Ioi (0:ℝ)) := by
  have hp : 0 < (1:ℝ) := by norm_num
  have hb : 0 < Real.pi/8 := div_pos Real.pi_pos (by norm_num)
  have HR (n : ℕ) : IntegrableOn (fun y : ℝ => y^n*Real.exp (-(Real.pi/8)*y)) (Ioi (0:ℝ)) := by
    simpa only [Real.rpow_one,Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hp hb
  have H := ((HR 1).add ((HR 2).const_mul 2)).add (HR 3)
  apply H.congr_fun _ measurableSet_Ioi
  intro y hy
  simp only [Pi.add_apply,pow_one]
  ring

/-- The complete positive imaginary off-saddle tail is exponentially
smaller than the reference exp(a*S(z₊)). The original scalar
normalization is kept explicit. No finite truncation of the tail is
assumed. -/
theorem eventually_frozenMellin_positive_axial_subset_of_RR (T b X δ : ℝ)
    (hb : 0<b) (hδ : 0<δ) (hδ' : δ<mellinSaddleHeight) :
    ∃ C κ : ℝ, 0<C ∧ 0<κ ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T, ∀ Z > (0:ℝ),
          let a := criticalWindowRadius q
          |mellinModePhaseCoordinate a Z t|≤X →
          ∀ V : Set ℝ, MeasurableSet V → V⊆{y : ℝ | b≤y ∧ δ≤|y-mellinSaddleHeight|} →
          ‖∫ y in V,
             frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*((y:ℂ)*Complex.I))‖ ≤
            C*Real.exp (((a:ℝ)+3/2)*Real.log (a:ℝ)+t+
              (a:ℝ)*((mellinBasePhase mellinBaseUpperSaddle 0).re-κ)) := by
  obtain ⟨γ,hγ,HG⟩ := mellinBasePhase_uniform_positive_axial_gap hδ hδ'
  obtain ⟨C,hC,HC⟩ := mellinLocalAmplitude_axial_poly_bound hb X
  let κ := γ/2
  let S₀ := (mellinBasePhase mellinBaseUpperSaddle 0).re
  let U : Set ℝ := {y | b≤y ∧ δ≤|y-mellinSaddleHeight|}
  let g (y : ℝ) := (1+y)^2*(y*Real.exp (-(Real.pi/8)*y))
  let J := ∫ y in U, g y
  let C' := C*Real.exp (-(S₀-γ))*(1+|J|)
  have hκ : 0<κ := half_pos hγ
  have hC' : 0<C' := by unfold C'; positivity
  have hUm : MeasurableSet U := by
    have HH : Measurable (fun y : ℝ => |y-mellinSaddleHeight|) := by fun_prop
    exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_const HH)
  have hGU : IntegrableOn g U := axialWeight_integrable.mono_set (fun _ hy => hb.trans_le hy.1)
  refine ⟨C',κ,hC',hκ,?_⟩
  have hA := tendsto_criticalWindowRadius_atTop
  filter_upwards [hA.eventually HC,
    hA.eventually ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (10/b))),
    eventually_frozenThetaInverseSymbol_exp_small_of_RR T b κ hb hκ,eventually_criticalFloor_bounds]
      with q HA HL HS HF r hr hRR t ht Z hZ a hx V hVm hVU
  let x := mellinModePhaseCoordinate a Z t
  let P := ((a:ℝ)+3/2)*Real.log (a:ℝ)+t
  let F (y : ℝ) := frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*((y:ℂ)*Complex.I))
  let B : ℝ := C*Real.exp (P+(a:ℝ)*(S₀-κ)-(S₀-γ))
  have ha : 0<a := zero_lt_one.trans_le HF.2.2.1
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have ha₁ : 1≤(a:ℝ) := by exact_mod_cast HF.2.2.1
  have hB : 0<B := by unfold B; positivity
  have Hnorm (y : ℝ) (hy : y∈U) : ‖F y‖≤B*g y := by
    let z := (y:ℂ)*Complex.I
    let w := (a:ℂ)*(-z/4)
    have hy₀ : 0<y := hb.trans_le hy.1
    have hz : ‖z‖=y := by simp [z,abs_of_pos hy₀]
    have hZ₀ : z≠0 := norm_pos_iff.mp (by rwa [hz])
    have hw : ‖w‖=(a:ℝ)*y/4 := by
      unfold w
      rw [norm_mul,Complex.norm_natCast,norm_div,norm_neg,hz]
      norm_num
      ring
    have hs : (2*(1/2:ℝ)-1)*‖w‖≤w.re := by
      unfold w z
      rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.mul_re,Complex.div_ofReal_re,
        Complex.neg_re,Complex.mul_re]
      simp
    have hwL : max 1 (2*(5/4:ℝ))≤‖w‖ := by
      norm_num
      rw [hw]
      have HH := (div_le_iff₀ hb).mp HL
      have HH' := mul_le_mul_of_nonneg_left hy.1 haR.le
      linarith only [HH,HH']
    have HPsi := HS r hr hRR t ht z (by simpa [hz] using hy.1)
    have HAm := HA y hy.1 x hx
    have HGap := HG y hy₀ hy.2 x
    have HReal := mellinBasePhase_real_on_positive_axis_all_x hy₀ x
    change ‖frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*z)‖≤_
    rw [frozenMellinIntegrand_eq_local_phase ha hZ t hZ₀ (by norm_num) (by norm_num) hs hwL]
    simp only [norm_mul,Complex.norm_exp,Complex.add_re,Complex.mul_re,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,zero_sub,sub_zero,Complex.natCast_re,Complex.natCast_im]
    rw [show ((3/2:ℂ)).re=3/2 by norm_num]
    change Real.exp P*‖frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*z)‖*
      Real.exp ((a:ℝ)*(mellinBasePhase z x).re)*‖mellinLocalAmplitude a z x‖≤_
    have Hmain : (a:ℝ)*(mellinBasePhase z x).re ≤
        ((a:ℝ)-1)*(S₀-γ)+(Real.log y-Real.pi*y/8) := by
      change (mellinBasePhase z x).re≤S₀-γ at HGap
      have HH := mul_le_mul_of_nonneg_left HGap (sub_nonneg.mpr ha₁)
      change (mellinBasePhase z x).re=Real.log y-Real.pi*y/8 at HReal
      linarith only [HH,HReal]
    calc
      _ ≤ Real.exp P*Real.exp (κ*(a:ℝ))*
          Real.exp (((a:ℝ)-1)*(S₀-γ)+(Real.log y-Real.pi*y/8))*(C*(1+y)^2) := by
        gcongr
      _ = _ := by
        have HE : Real.exp (((a:ℝ)-1)*(S₀-γ)+(Real.log y-Real.pi*y/8)) =
          Real.exp (((a:ℝ)-1)*(S₀-γ))*(y*Real.exp (-(Real.pi/8)*y)) := by
          rw [Real.exp_add,show Real.log y-Real.pi*y/8=Real.log y+(-(Real.pi/8))*y by ring,
            Real.exp_add,Real.exp_log hy₀]
        have HBex : Real.exp P*Real.exp (κ*(a:ℝ))*Real.exp (((a:ℝ)-1)*(S₀-γ)) =
          Real.exp (P+(a:ℝ)*(S₀-κ)-(S₀-γ)) := by
          rw [← Real.exp_add,← Real.exp_add]
          congr 1
          unfold κ
          ring
        rw [HE]
        unfold B g
        rw [← HBex]
        ring
  have HGae : ∀ᵐ y ∂volume.restrict V, ‖F y‖≤B*g y :=
    (ae_restrict_iff' hVm).mpr (Eventually.of_forall (fun y hy => Hnorm y (hVU hy)))
  change ‖∫ y in V, F y‖≤_
  have Hn := norm_integral_le_of_norm_le ((hGU.mono_set hVU).const_mul B) HGae
  rw [integral_const_mul] at Hn
  have hg₀ : 0≤ᵐ[volume.restrict U] g :=
    (ae_restrict_iff' hUm).mpr (Eventually.of_forall (fun y hy => by
      have hy₀ : 0<y := hb.trans_le hy.1
      unfold g; positivity))
  have HJ : (∫ y in V, g y) ≤ J := setIntegral_mono_set hGU hg₀ (Eventually.of_forall hVU)
  refine Hn.trans ((mul_le_mul_of_nonneg_left HJ hB.le).trans ?_)
  change B*J≤C'*Real.exp (P+(a:ℝ)*(S₀-κ))
  calc
    _ ≤ B*(1+|J|) := mul_le_mul_of_nonneg_left (by linarith only [le_abs_self J]) hB.le
    _ = _ := by unfold B C'; rw [Real.exp_sub,Real.exp_neg]; ring

theorem eventually_frozenMellin_positive_axial_tail_of_RR (T b X δ : ℝ)
    (hb : 0<b) (hδ : 0<δ) (hδ' : δ<mellinSaddleHeight) :
    ∃ C κ : ℝ, 0<C ∧ 0<κ ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T, ∀ Z > (0:ℝ),
          let a := criticalWindowRadius q
          |mellinModePhaseCoordinate a Z t|≤X →
          ‖∫ y in {y : ℝ | b≤y ∧ δ≤|y-mellinSaddleHeight|},
             frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*((y:ℂ)*Complex.I))‖ ≤
            C*Real.exp (((a:ℝ)+3/2)*Real.log (a:ℝ)+t+
              (a:ℝ)*((mellinBasePhase mellinBaseUpperSaddle 0).re-κ)) := by
  obtain ⟨C,κ,hC,hκ,H⟩ := eventually_frozenMellin_positive_axial_subset_of_RR T b X δ hb hδ hδ'
  refine ⟨C,κ,hC,hκ,?_⟩
  filter_upwards [H] with q HQ r hr hRR t ht Z hZ a hx
  have HH : Measurable (fun y : ℝ => |y-mellinSaddleHeight|) := by fun_prop
  exact HQ r hr hRR t ht Z hZ hx _
    ((measurableSet_le measurable_const measurable_id).inter (measurableSet_le measurable_const HH))
    (Subset.rfl)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_frozenMellin_positive_axial_tail_of_RR

#print axioms Nuttall.LimitTwo.eventually_frozenMellin_positive_axial_subset_of_RR
