import Nuttall.LimitTwoMellinUniformUpper

/-! A uniform bound on the actual whole near mode, with a
time-range-independent scalar suitable for summing competitors. -/
namespace Nuttall.LimitTwo

open Complex Set Filter Metric MeasureTheory
open scoped Topology Interval ComplexConjugate

/-- A sequentially proved uniform lower bound on the actual phase:
for any fixed tolerance, choose one common near neighborhood and
one eventual rank threshold, uniformly in t and RR witnesses. -/
theorem eventually_mellinPerturbedPhase_re_near_base_lower_of_RR (T ε : ℝ) (hε : 0<ε) :
    ∃ d > (0:ℝ), ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T, ∀ x : ℝ, |x|≤d →
          ∀ w∈closedBall mellinBaseUpperSaddle d,
            (mellinBasePhase mellinBaseUpperSaddle 0).re-ε≤(mellinPerturbedPhase q t x w).re := by
  classical
  by_contra H
  push_neg at H
  let d (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have Hd (j : ℕ) : ∃ q≥j, ∃ r>q+1, reverseSignRegular (psi (2*q)) r ∧
      ∃ t∈Ioc (0:ℝ) T, ∃ x : ℝ, |x|≤d j ∧
        ∃ w∈closedBall mellinBaseUpperSaddle (d j),
          (mellinPerturbedPhase q t x w).re<(mellinBasePhase mellinBaseUpperSaddle 0).re-ε := by
    exact (frequently_atTop.1 (H (d j) (by unfold d; positivity))) j
  choose q hq r hr hRR t ht x hx w hw hFail using Hd
  -- A monotone q is not needed: for each threshold, q j≥j.
  have hqt : Tendsto q atTop atTop := tendsto_atTop.2 fun n =>
    (eventually_ge_atTop n).mono fun j hj => hj.trans (hq j)
  have hdt : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hxt : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun j => norm_nonneg _) (fun j => by simpa [Real.norm_eq_abs] using hx j) hdt
  have hwt : Tendsto w atTop (𝓝 mellinBaseUpperSaddle) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun j => dist_nonneg) (fun j => hw j) hdt
  have Ht := (Complex.continuous_re.tendsto _).comp (tendsto_mellinPerturbedPhase_center_of_RR T
    hqt hxt hwt (Eventually.of_forall fun j => ⟨hr j,hRR j,ht j⟩))
  have HC : ∀ᶠ j in atTop,
      (mellinBasePhase mellinBaseUpperSaddle 0).re-ε<(mellinPerturbedPhase (q j) (t j) (x j) (w j)).re :=
    Ht.eventually (Ioi_mem_nhds (sub_lt_self _ hε))
  obtain ⟨j,hj⟩ := HC.exists
  exact (not_lt_of_ge (hFail j).le) hj

/-- Actual real near-mode upper bound with a fixed constant valid
for any compact time range chosen later. In particular, the mode
comparison may choose the time range *after* seeing the constant. -/
theorem exists_actual_maskedNearThetaMode_universal_upper :
    ∃ C > (0:ℝ), ∀ T : ℝ,
      ∃ d > (0:ℝ), ∀ᶠ q : ℕ in atTop,
        ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
          ∀ t∈Ioc (0:ℝ) T, ∀ n : ℕ, 0<n →
            let a := criticalWindowRadius q
            let x := mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t
            |x|<d → ∀ w∈closedBall mellinBaseUpperSaddle d,
            mellinPerturbedPhaseZ q t x w=0 →
            |maskedNearThetaMode (Finset.range (q+1)) q a n t d| ≤
              C*Real.sqrt (a:ℝ)*‖mellinSaddleFactor q t x w‖ := by
  obtain ⟨B,hB,HB⟩ := exists_mellinSaddleLocalIntegral_universal_bound
  let C := (2*B+1)/(2*Real.pi)
  have hC : 0<C := by unfold C; positivity [Real.pi_pos]
  refine ⟨C,hC,?_⟩
  intro T
  obtain ⟨d₁,δ,hd₁,hδ,hδ',HGauss⟩ := HB T
  obtain ⟨b,d₂,C₂,κ,hb,hd₂,hC₂,hκ,HDec⟩ := eventually_mellinSaddle_decomposition_of_RR T hδ hδ'
  obtain ⟨d₃,hd₃,HF⟩ := eventually_mellinPerturbedPhase_re_near_base_lower_of_RR T (κ/4) (by positivity)
  let d := min 1 (min d₁ (min d₂ d₃))
  have hd : 0<d := lt_min zero_lt_one (lt_min hd₁ (lt_min hd₂ hd₃))
  have hd₀ : d≤1 := min_le_left ..
  have hd₁' : d≤d₁ := (min_le_right ..).trans (min_le_left ..)
  have hd₂' : d≤d₂ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hd₃' : d≤d₃ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  have hAa := tendsto_criticalWindowRadius_atTop
  have hAR := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hAa
  have Hsmall : ∀ᶠ q : ℕ in atTop,
      C₂*(Real.sqrt (criticalWindowRadius q:ℝ)*Real.exp (-(κ/2)*(criticalWindowRadius q:ℝ)))≤1 := by
    have H := (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (κ/2) (half_pos hκ)).comp hAR).const_mul C₂)
    have H₁ : ∀ᶠ q : ℕ in atTop,
        C₂*((criticalWindowRadius q:ℝ)^(1/2:ℝ)*Real.exp (-(κ/2)*(criticalWindowRadius q:ℝ)))≤1 := by
      simpa using H.eventually (Iic_mem_nhds (show C₂*(0:ℝ)<1 by simp))
    simpa only [Real.sqrt_eq_rpow] using H₁
  refine ⟨d,hd,?_⟩
  filter_upwards [HGauss,HDec,HF,Hsmall,eventually_criticalFloor_bounds,
    eventually_frozenThetaInverseSymbol_axis_exp_lower_of_RR T mellinSaddleHeight (κ/4)
      mellinSaddleHeight_pos (by positivity)]
    with q HGq HDq HFq HSq HFlo Hψ r hr hRR t ht n hn a x hx w hw Hstat
  let Z := (n:ℝ)^2*Real.pi
  let K := mellinSaddleFactor q t x w
  let L := mellinSaddleLocalIntegral q t x w δ
  let S₀ := (mellinBasePhase mellinBaseUpperSaddle 0).re
  let P := ((a:ℝ)+3/2)*Real.log (a:ℝ)+t
  let σ := -((a:ℝ)*b)/2
  have ha : 0<(a:ℝ) := by exact_mod_cast (show 0<criticalWindowRadius q from zero_lt_one.trans_le HFlo.2.2.1)
  have hσ : σ<0 := by unfold σ; linarith only [mul_pos ha hb]
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hZ : 0<Z := by unfold Z; positivity [Real.pi_pos]
  have hS : 0<Real.sqrt (a:ℝ) := Real.sqrt_pos.mpr ha
  have hSq : Real.sqrt (a:ℝ)*Real.sqrt (a:ℝ)=(a:ℝ) := by
    simpa [pow_two] using Real.sq_sqrt ha.le
  obtain ⟨E,HD₁,HD₂⟩ := HDq r hr hRR t ht Z hZ (hx.le.trans hd₂') w (closedBall_subset_closedBall hd₂' hw)
  have H_L : ‖L‖≤B/Real.sqrt (a:ℝ) :=
    HGq r hr hRR t ht x (hx.le.trans hd₀) w (closedBall_subset_closedBall hd₁' hw) Hstat
  have H_K : Real.exp (P+(a:ℝ)*(S₀-κ/2))≤‖K‖ := by
    have HP := HFq r hr hRR t ht x (hx.le.trans hd₃') w (closedBall_subset_closedBall hd₃' hw)
    have Hψ' := Hψ r hr hRR t ht
    unfold K
    rw [norm_mellinSaddleFactor]
    change Real.exp (P+(a:ℝ)*(S₀-κ/2)) ≤
      Real.exp (P+(a:ℝ)*(mellinPerturbedPhase q t x w).re)*
        ‖frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*mellinBaseUpperSaddle)‖
    rw [show P+(a:ℝ)*(S₀-κ/2)=(P+(a:ℝ)*(S₀-κ/4))+(-(κ/4)*(a:ℝ)) by ring,Real.exp_add]
    apply mul_le_mul
    · exact Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left HP ha.le) _)
    · exact Hψ'
    · positivity
    · positivity
  have H_E : ‖E‖≤‖K‖/Real.sqrt (a:ℝ) := by
    apply (le_div_iff₀ hS).mpr
    have HH := mul_le_mul_of_nonneg_right HD₂ hS.le
    refine HH.trans ?_
    change C₂*Real.exp (P+(a:ℝ)*(S₀-κ))*Real.sqrt (a:ℝ)≤‖K‖
    rw [show P+(a:ℝ)*(S₀-κ)=(P+(a:ℝ)*(S₀-κ/2))+(-(κ/2)*(a:ℝ)) by ring, Real.exp_add]
    have H : C₂*(Real.sqrt (a:ℝ)*Real.exp (-(κ/2)*(a:ℝ)))≤1 := HSq
    exact (show C₂*(Real.exp (P+(a:ℝ)*(S₀-κ/2))*Real.exp (-(κ/2)*(a:ℝ)))*Real.sqrt (a:ℝ)=
      (C₂*(Real.sqrt (a:ℝ)*Real.exp (-(κ/2)*(a:ℝ))))*Real.exp (P+(a:ℝ)*(S₀-κ/2)) by ring).le.trans
      ((mul_le_of_le_one_left (Real.exp_pos _).le H).trans H_K)
  have H_mask : 0<n ∧
      |Real.log ((Real.pi*Real.exp (4*t)*(n:ℝ)^2)/((a:ℝ)*(2/Real.pi)))|<d := by
    refine ⟨hn,?_⟩
    rw [show Real.pi*Real.exp (4*t)*(n:ℝ)^2=Z*Real.exp (4*t) by unfold Z; ring]
    exact hx
  have H_g : ((maskedNearThetaMode (Finset.range (q+1)) q a n t d:ℝ):ℂ) =
      (1/(2*Real.pi):ℝ) • ((a:ℝ) • (conj (K*L)+K*L+E)) := by
    rw [maskedNearThetaMode_eq_mellinLine hσ,if_pos H_mask]
    unfold mellinLineTimeIntegral
    simp only [pow_zero,one_mul]
    change (1/(2*Real.pi):ℝ) • (∫ y : ℝ,
      frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((σ:ℂ)+(y:ℂ)*Complex.I)) = _
    rw [HD₁]
  have H_pair : ‖conj (K*L)+K*L+E‖≤(2*B+1)*‖K‖/Real.sqrt (a:ℝ) := by
    have H₁ := norm_add_le (conj (K*L)+K*L) E
    have H₂ := norm_add_le (conj (K*L)) (K*L)
    rw [Complex.norm_conj,norm_mul] at H₂
    have H₃ := mul_le_mul_of_nonneg_left H_L (norm_nonneg K)
    calc
      _ ≤ 2*(‖K‖*(B/Real.sqrt (a:ℝ)))+‖K‖/Real.sqrt (a:ℝ) := by linarith only [H₁,H₂,H₃,H_E]
      _ = _ := by ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,H_g,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (by positivity [Real.pi_pos] : 0<(1:ℝ)/(2*Real.pi)),abs_of_pos ha]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H_pair ha.le) (by positivity [Real.pi_pos])).trans_eq ?_
  unfold C
  have HAs : (a:ℝ)/Real.sqrt (a:ℝ)=Real.sqrt (a:ℝ) := (div_eq_iff hS.ne').mpr hSq.symm
  calc
    _ = (2*B+1)/(2*Real.pi)*((a:ℝ)/Real.sqrt (a:ℝ))*‖K‖ := by ring
    _ = _ := by rw [HAs]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exists_actual_maskedNearThetaMode_universal_upper
