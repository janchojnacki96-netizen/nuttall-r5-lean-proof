import Nuttall.LimitTwoMellinActualPhaseMotion
import Nuttall.LimitTwoMellinModeAsymptotic

/-! Match the unwrapped growing phase with the verified amplitude
and the real cosine of the actual near-mode asymptotic. -/
namespace Nuttall.LimitTwo

open Complex Set Filter Metric
open scoped Topology ComplexConjugate

noncomputable def mellinModeUnwrappedAngle (q : ℕ) (t x : ℝ) (z : ℂ) : ℝ :=
  (criticalWindowRadius q:ℝ)*(mellinRawStationaryPhase q t x z).im+
    Complex.arg mellinGaussianCoefficient

private theorem exp_div_norm_eq_exp_im (z : ℂ) :
    Complex.exp z/(‖Complex.exp z‖:ℂ) = Complex.exp ((z.im:ℂ)*Complex.I) := by
  rw [Complex.norm_exp,Complex.ofReal_exp,← Complex.exp_sub]
  congr 1
  linear_combination -(Complex.re_add_im z)

theorem eventually_mellinPrincipalPair_eq_cosine_of_RR (T : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
      ∀ t∈Ioc (0:ℝ) T, ∀ x : ℝ, ∀ w : ℂ,
        let K := mellinSaddleFactor q t x w
        let G := (K/(‖K‖:ℂ))*mellinGaussianCoefficient
        conj G+G=((2*‖mellinGaussianCoefficient‖*Real.cos (mellinModeUnwrappedAngle q t x w):ℝ):ℂ) := by
  let c := mellinSaddleHeight/2
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  obtain ⟨D,hD,H⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 0
  filter_upwards [H,eventually_criticalFloor_bounds] with q HQ HF r hr hRR t ht x w K G
  let a := criticalWindowRadius q
  let B := ((a:ℝ)+3/2)*Real.log (a:ℝ)+t
  let V := (B:ℂ)+(a:ℂ)*mellinRawStationaryPhase q t x w
  have ha : (a:ℂ)≠0 := by exact_mod_cast (show criticalWindowRadius q≠0 from
    (zero_lt_one.trans_le HF.2.2.1).ne')
  have hw : c≤|mellinBaseUpperSaddle.im| := by
    rw [mellinBaseUpperSaddle_im,abs_of_pos mellinSaddleHeight_pos]
    exact (half_lt_self mellinSaddleHeight_pos).le
  have Hψ := (HQ r hr hRR t ht mellinBaseUpperSaddle hw).1
  have HK : K=Complex.exp V := by
    change Complex.exp (((a:ℂ)+3/2)*(Real.log (a:ℝ):ℂ)+(t:ℂ))*
      frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*mellinBaseUpperSaddle)*
      Complex.exp ((a:ℂ)*mellinPerturbedPhase q t x w) =
      Complex.exp ((B:ℂ)+(a:ℂ)*mellinRawStationaryPhase q t x w)
    have Hψ' : Complex.exp (thetaMellinCanonicalLog q t mellinBaseUpperSaddle) =
      frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*mellinBaseUpperSaddle) := Hψ
    rw [← Hψ']
    simp_rw [← Complex.exp_add]
    congr 1
    unfold mellinRawStationaryPhase mellinPerturbedPhase B
    push_cast
    have a_eq : (criticalWindowRadius q:ℂ)=(a:ℂ) := rfl
    rw [a_eq]
    field_simp
    ring
  have HV : V.im=(a:ℝ)*(mellinRawStationaryPhase q t x w).im := by
    simp [V,Complex.add_im,Complex.mul_im]
  have HG : G = (‖mellinGaussianCoefficient‖:ℂ)*
      Complex.exp ((mellinModeUnwrappedAngle q t x w:ℂ)*Complex.I) := by
    have H : G=Complex.exp (((a:ℝ)*(mellinRawStationaryPhase q t x w).im:ℝ) • Complex.I)*
        mellinGaussianCoefficient := by
      unfold G
      rw [HK,exp_div_norm_eq_exp_im,HV,Complex.real_smul]
    rw [H]
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I mellinGaussianCoefficient]
    unfold mellinModeUnwrappedAngle
    rw [Complex.real_smul,mul_left_comm,← Complex.exp_add]
    congr 2
    rw [Complex.ofReal_add,add_mul]
  have HGr : G.re=‖mellinGaussianCoefficient‖*Real.cos (mellinModeUnwrappedAngle q t x w) := by
    rw [HG,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_re]
    have E₁ (y : ℝ) : ((y:ℂ)*Complex.I).re=0 := by simp [Complex.mul_re]
    have E₂ (y : ℝ) : ((y:ℂ)*Complex.I).im=y := by simp [Complex.mul_im]
    rw [E₁,E₂,Real.exp_zero,one_mul]
  rw [add_comm,Complex.add_conj,HGr]
  push_cast
  ring

theorem tendsto_maskedNearThetaMode_cosine_error_of_RR {ι : Type*} {l : Filter ι}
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
      (2*Real.pi*Real.sqrt (a:ℝ)/((a:ℝ)*‖K‖)) *
        maskedNearThetaMode (Finset.range (q i+1)) (q i) a (n i) (t i) cutoff -
        2*‖mellinGaussianCoefficient‖*Real.cos (mellinModeUnwrappedAngle (q i) (t i) x (w i)))
      l (𝓝 0) := by
  have H := (Complex.continuous_re.tendsto (0:ℂ)).comp
    (tendsto_maskedNearThetaMode_saddle_error_of_RR T cutoff hcut hq hx hw HR)
  simp only [Complex.zero_re] at H
  apply H.congr'
  filter_upwards [hq.eventually (eventually_mellinPrincipalPair_eq_cosine_of_RR T),HR] with i HI Hrr
  dsimp only [Function.comp_def]
  rw [HI (r i) Hrr.1 Hrr.2.1 (t i) Hrr.2.2.1]
  simp only [Complex.real_smul,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- The oscillator angle in the cosine term has derivative a·v,
with v uniformly close to the upper saddle height on a small
physical x neighborhood. -/
theorem eventually_mellinModeAngle_speed_of_RR (T ε : ℝ) (hε : 0<ε) :
    ∃ η C : ℝ, 0<η ∧ 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r → ∀ Z > (0:ℝ),
        let a := criticalWindowRadius q
        let X := fun t => mellinModePhaseCoordinate a Z t
        ∃ w : ℝ → ℂ, ∀ t∈Ioo (0:ℝ) T, |X t|<η →
          mellinPerturbedPhaseZ q t (X t) (w t)=0 ∧
          ‖w t-mellinBaseUpperSaddle‖≤ε ∧
          ∃ v : ℝ, HasDerivAt (fun s => mellinModeUnwrappedAngle q s (X s) (w s)) ((a:ℝ)*v) t ∧
            |v-mellinSaddleHeight|≤ε+C/Real.log q := by
  obtain ⟨η,C,hη,hC,H⟩ := eventually_mellinActualPhase_speed_of_RR T ε hε
  refine ⟨η,C,hη,hC,?_⟩
  filter_upwards [H] with q HQ r hr hRR Z hZ a X
  obtain ⟨w,HW⟩ := HQ r hr hRR Z hZ
  refine ⟨w,?_⟩
  intro t ht hx
  obtain ⟨H₁,H₂,v,hv,HV⟩ := HW t ht hx
  exact ⟨H₁,H₂,v,((hv.const_mul (a:ℝ)).add_const (Complex.arg mellinGaussianCoefficient)),HV⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.tendsto_maskedNearThetaMode_cosine_error_of_RR
#print axioms Nuttall.LimitTwo.eventually_mellinModeAngle_speed_of_RR
