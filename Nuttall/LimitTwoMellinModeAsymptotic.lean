import Nuttall.LimitTwoMellinSaddleError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual near-mode counterpart of (11.3) in shrinking x
neighbourhoods. The complex normalization keeps the exact phase. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric MeasureTheory
open scoped Topology Interval ComplexConjugate

noncomputable def mellinGaussianCoefficient : ℂ :=
  mellinAmplitudeCenter*((Real.pi:ℂ)/(mellinBasePhaseZZ mellinBaseUpperSaddle/2))^(1/2:ℂ)

theorem mellinGaussianCoefficient_ne_zero : mellinGaussianCoefficient ≠ 0 := by
  unfold mellinGaussianCoefficient
  apply mul_ne_zero mellinAmplitudeCenter_ne_zero
  apply Complex.cpow_ne_zero_iff.mpr
  left
  apply div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  apply div_ne_zero _ (by norm_num)
  rw [mellinBasePhaseZZ_at_upperSaddle]
  intro H
  have H' := congrArg Complex.re H
  simp [Complex.add_re,Complex.mul_re,pow_two] at H'

private theorem norm_mellinSaddleFactor (q : ℕ) (t x : ℝ) (w : ℂ) :
    let a := criticalWindowRadius q
    ‖mellinSaddleFactor q t x w‖ =
      Real.exp (((a:ℝ)+3/2)*Real.log (a:ℝ)+t+
        (a:ℝ)*(mellinPerturbedPhase q t x w).re)*
        ‖frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*mellinBaseUpperSaddle)‖ := by
  intro a
  unfold mellinSaddleFactor
  change ‖Complex.exp (((a:ℂ)+3/2)*(Real.log (a:ℝ):ℂ)+(t:ℂ))*
    frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*mellinBaseUpperSaddle)*
    Complex.exp ((a:ℂ)*mellinPerturbedPhase q t x w)‖ = _
  simp only [norm_mul,Complex.norm_exp,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,
    Complex.natCast_re,Complex.natCast_im]
  rw [show (3/2:ℂ).re=3/2 by norm_num]
  simp_rw [Real.exp_add]
  ring

private theorem eventual_norm_mellinSaddleFactor_lower {ι : Type*} {l : Filter ι} (T κ : ℝ)
    (hκ : 0<κ) {q r : ι → ℕ} {t x : ι → ℝ} {w : ι → ℂ}
    (hq : Tendsto q l atTop) (hx : Tendsto x l (𝓝 0))
    (hw : Tendsto w l (𝓝 mellinBaseUpperSaddle))
    (HR : ∀ᶠ i in l, q i+1<r i ∧ reverseSignRegular (psi (2*q i)) (r i) ∧ t i∈Ioc (0:ℝ) T) :
    ∀ᶠ i in l,
      let a := criticalWindowRadius (q i)
      Real.exp (((a:ℝ)+3/2)*Real.log (a:ℝ)+t i+
        (a:ℝ)*((mellinBasePhase mellinBaseUpperSaddle 0).re-κ/2)) ≤
        ‖mellinSaddleFactor (q i) (t i) (x i) (w i)‖ := by
  let S₀ := (mellinBasePhase mellinBaseUpperSaddle 0).re
  have H := (Complex.continuous_re.tendsto _).comp (tendsto_mellinPerturbedPhase_center_of_RR T hq hx hw HR)
  have Hnear : ∀ᶠ i in l, S₀-κ/4≤(mellinPerturbedPhase (q i) (t i) (x i) (w i)).re :=
    H.eventually (Ici_mem_nhds (by linarith only [hκ]))
  filter_upwards [Hnear,HR,hq.eventually
    (eventually_frozenThetaInverseSymbol_axis_exp_lower_of_RR T mellinSaddleHeight (κ/4)
      mellinSaddleHeight_pos (by positivity))] with i HA Hrr HS a
  let P := ((a:ℝ)+3/2)*Real.log (a:ℝ)+t i
  have Hψ := HS (r i) Hrr.1 Hrr.2.1 (t i) Hrr.2.2
  have hA : 0≤(a:ℝ) := by dsimp [a]; positivity
  rw [norm_mellinSaddleFactor]
  change Real.exp (P+(a:ℝ)*(S₀-κ/2)) ≤
    Real.exp (P+(a:ℝ)*(mellinPerturbedPhase (q i) (t i) (x i) (w i)).re)*
      ‖frozenThetaInverseSymbol (Finset.range (q i+1)) (q i) (t i) ((a:ℂ)*mellinBaseUpperSaddle)‖
  have E : P+(a:ℝ)*(S₀-κ/2) = (P+(a:ℝ)*(S₀-κ/4))+(-(κ/4)*(a:ℝ)) := by ring
  rw [E,Real.exp_add]
  change _ ≤ Real.exp (P+(a:ℝ)*(mellinPerturbedPhase (q i) (t i) (x i) (w i)).re)*_
  apply mul_le_mul
  · exact Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left HA hA) _)
  · exact Hψ
  · positivity
  · positivity

private theorem normalized_pair_error_bound (K G L E : ℂ) (s : ℝ) (hs : 0≤s) (hK : 0<‖K‖) :
    ‖(s/‖K‖:ℝ) • (conj (K*L)+K*L+E) -
        (conj ((K/(‖K‖:ℂ))*G)+(K/(‖K‖:ℂ))*G)‖ ≤
      2*‖s • L-G‖+(s/‖K‖)*‖E‖ := by
  let P := K/(‖K‖:ℂ)
  have hP : ‖P‖=1 := by
    unfold P
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK,div_self hK.ne']
  let D := P*(s • L-G)
  have H : (s/‖K‖:ℝ) • (conj (K*L)+K*L+E) -
        (conj ((K/(‖K‖:ℂ))*G)+(K/(‖K‖:ℂ))*G) =
      conj D+D+(s/‖K‖:ℝ) • E := by
    unfold D P
    push_cast
    simp only [Complex.real_smul,map_add,map_sub,map_mul,map_div₀,Complex.conj_ofReal,Complex.ofReal_div]
    ring
  rw [H]
  have H₁ := norm_add_le (conj D+D) ((s/‖K‖:ℝ) • E)
  have H₂ := norm_add_le (conj D) D
  rw [Complex.norm_conj] at H₂
  have H₃ : ‖D‖=‖s • L-G‖ := by unfold D; rw [norm_mul,hP,one_mul]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs hK.le)] at H₁
  linarith only [H₁,H₂,H₃]

/-- Fixed nonzero Gaussian coefficient and the true complex saddle
phase of each real near mode. On every shrinking-x physical RR
family the normalized residual converges to zero, even when the
paired main term exactly cancels. The normalization is positive
eventually, as proved from the true symbol rather than assumed. -/
theorem tendsto_maskedNearThetaMode_saddle_error_of_RR {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (T cutoff : ℝ) (hcut : 0<cutoff)
    {q r n : ι → ℕ} {t : ι → ℝ} {w : ι → ℂ}
    (hq : Tendsto q l atTop)
    (hx : Tendsto (fun i => mellinModePhaseCoordinate (criticalWindowRadius (q i))
      ((n i:ℝ)^2*Real.pi) (t i)) l (𝓝 0))
    (hw : Tendsto w l (𝓝 mellinBaseUpperSaddle))
    (HR : ∀ᶠ i in l, q i+1<r i ∧ reverseSignRegular (psi (2*q i)) (r i) ∧
      t i∈Ioc (0:ℝ) T ∧ 0<n i ∧
      mellinPerturbedPhaseZ (q i) (t i) (mellinModePhaseCoordinate (criticalWindowRadius (q i))
          ((n i:ℝ)^2*Real.pi) (t i)) (w i)=0) :
    Tendsto (fun i =>
      let a := criticalWindowRadius (q i)
      let x := mellinModePhaseCoordinate a ((n i:ℝ)^2*Real.pi) (t i)
      let K := mellinSaddleFactor (q i) (t i) x (w i)
      let G := (K/(‖K‖:ℂ))*mellinGaussianCoefficient
      (2*Real.pi*Real.sqrt (a:ℝ)/((a:ℝ)*‖K‖):ℝ) •
        ((maskedNearThetaMode (Finset.range (q i+1)) (q i) a (n i) (t i) cutoff:ℝ):ℂ) -
        (conj G+G)) l (𝓝 0) := by
  let a (i : ι) := criticalWindowRadius (q i)
  let Z (i : ι) := (n i:ℝ)^2*Real.pi
  let x (i : ι) := mellinModePhaseCoordinate (a i) (Z i) (t i)
  let K (i : ι) := mellinSaddleFactor (q i) (t i) (x i) (w i)
  let S₀ := (mellinBasePhase mellinBaseUpperSaddle 0).re
  let s (i : ι) := Real.sqrt (a i:ℝ)
  let g (i : ι) : ℂ := ((maskedNearThetaMode (Finset.range (q i+1)) (q i) (a i) (n i) (t i) cutoff:ℝ):ℂ)
  let P (i : ι) := (K i/(‖K i‖:ℂ))*mellinGaussianCoefficient
  let err (i : ι) := (2*Real.pi*s i/((a i:ℝ)*‖K i‖):ℝ) • g i-(conj (P i)+P i)
  obtain ⟨δ,hδ,hδ',HL⟩ := tendsto_actual_upper_local_gaussian_of_RR_small_radius (l:=l) T
  obtain ⟨b,d,C,κ,hb,hd,hC,hκ,HE⟩ := eventually_mellinSaddle_decomposition_of_RR T hδ hδ'
  let L (i : ι) := mellinSaddleLocalIntegral (q i) (t i) (x i) (w i) δ
  have HL' : Tendsto (fun i => s i • L i) l (𝓝 mellinGaussianCoefficient) :=
    HL hq hx hw (HR.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩))
  have HU : Tendsto (fun i => 2*‖s i • L i-mellinGaussianCoefficient‖) l (𝓝 0) := by
    simpa [sub_self] using ((HL'.sub_const mellinGaussianCoefficient).norm.const_mul (2:ℝ))
  have Ha := tendsto_criticalWindowRadius_atTop.comp hq
  have HaR := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Ha
  have HV : Tendsto (fun i => C*(s i*Real.exp (-(κ/2)*(a i:ℝ)))) l (𝓝 0) := by
    simpa [s,Real.sqrt_eq_rpow] using
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (κ/2) (half_pos hκ)).comp HaR).const_mul C)
  have HT := HU.add HV
  simp only [add_zero] at HT
  change Tendsto err l (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg (err i)) _ HT
  have hX := hx.eventually (closedBall_mem_nhds (0:ℝ) hd)
  have hW := hw.eventually (closedBall_mem_nhds mellinBaseUpperSaddle hd)
  have hCut := hx.eventually (Metric.ball_mem_nhds (0:ℝ) hcut)
  have hK := eventual_norm_mellinSaddleFactor_lower T κ hκ hq hx hw
    (HR.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩))
  filter_upwards [hq.eventually HE,hX,hW,hCut,hK,HR,Ha.eventually (eventually_gt_atTop 0)]
    with i HEi Hxi Hwi Hcut Hki HRi Hai
  have hAi : 0<(a i:ℝ) := by exact_mod_cast Hai
  let σ := -((a i:ℝ)*b)/2
  have hσ : σ<0 := by unfold σ; linarith only [mul_pos hAi hb]
  have hZ : 0<Z i := by unfold Z; positivity [Real.pi_pos,show 0<(n i:ℝ) by exact_mod_cast HRi.2.2.2.1]
  have hxi : |x i|≤d := by simpa [x,dist_eq_norm,Real.norm_eq_abs] using Hxi
  have hxc : |x i|<cutoff := by simpa [x,dist_eq_norm,Real.norm_eq_abs] using Hcut
  obtain ⟨E,HE₁,HE₂⟩ := HEi (r i) HRi.1 HRi.2.1 (t i) HRi.2.2.1 (Z i) hZ hxi (w i) Hwi
  have Hmask : 0<n i ∧ |Real.log ((Real.pi*Real.exp (4*t i)*(n i:ℝ)^2)/
      ((a i:ℝ)*(2/Real.pi)))|<cutoff := by
    refine ⟨HRi.2.2.2.1,?_⟩
    change |Real.log _|<cutoff
    have HA : Real.pi*Real.exp (4*t i)*(n i:ℝ)^2=Z i*Real.exp (4*t i) := by unfold Z; ring
    rw [HA]
    exact hxc
  have HG : g i = (1/(2*Real.pi):ℝ) • ((a i:ℝ) • (conj (K i*L i)+K i*L i+E)) := by
    unfold g
    rw [maskedNearThetaMode_eq_mellinLine hσ,if_pos Hmask]
    unfold mellinLineTimeIntegral
    simp only [pow_zero,one_mul]
    change (1/(2*Real.pi):ℝ) • (∫ y : ℝ,
      frozenMellinIntegrand (Finset.range (q i+1)) (q i) (a i) (t i) (Z i) ((σ:ℂ)+(y:ℂ)*Complex.I)) = _
    rw [HE₁]
  let B := ((a i:ℝ)+3/2)*Real.log (a i:ℝ)+t i
  have HKpos : 0<‖K i‖ := (Real.exp_pos _).trans_le Hki
  have Hnormalize : (2*Real.pi*s i/((a i:ℝ)*‖K i‖))*(1/(2*Real.pi))*(a i:ℝ)=s i/‖K i‖ := by
    field_simp [hAi.ne',Real.pi_ne_zero,HKpos.ne']
  have HRat : (s i/‖K i‖)*‖E‖ ≤ C*(s i*Real.exp (-(κ/2)*(a i:ℝ))) := by
    have hS : 0≤s i := Real.sqrt_nonneg _
    have HH : ‖E‖/‖K i‖ ≤ (C*Real.exp (B+(a i:ℝ)*(S₀-κ)))/
        Real.exp (B+(a i:ℝ)*(S₀-κ/2)) :=
      (div_le_div_of_nonneg_right HE₂ HKpos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) Hki)
    have HExp : (C*Real.exp (B+(a i:ℝ)*(S₀-κ)))/Real.exp (B+(a i:ℝ)*(S₀-κ/2)) =
        C*Real.exp (-(κ/2)*(a i:ℝ)) := by
      rw [mul_div_assoc,← Real.exp_sub]
      congr 2
      ring
    rw [HExp] at HH
    convert mul_le_mul_of_nonneg_left HH hS using 1 <;> ring
  change ‖err i‖ ≤ 2*‖s i • L i-mellinGaussianCoefficient‖+C*(s i*Real.exp (-(κ/2)*(a i:ℝ)))
  unfold err
  rw [HG,smul_smul,smul_smul,Hnormalize]
  exact (normalized_pair_error_bound (K i) mellinGaussianCoefficient (L i) E (s i)
    (Real.sqrt_nonneg _) HKpos).trans (add_le_add_right HRat _)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.tendsto_maskedNearThetaMode_saddle_error_of_RR
