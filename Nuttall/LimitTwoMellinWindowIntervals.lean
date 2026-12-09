import Nuttall.LimitTwoMellinActualPhaseMotion
import Nuttall.LimitTwoPhaseWindowGeometry

/-! Genuine closed time intervals on each disjoint near-mode window.
The construction needs only a small Lipschitz bound on the center,
not differentiability of its motion. -/
namespace Nuttall.LimitTwo

open Set Filter
open scoped Topology

/-- The exact positive-mode reference time at which x_n(t)=0. -/
noncomputable def mellinReferenceTime (a n : ℕ) : ℝ :=
  Real.log (2*(a:ℝ)/(Real.pi^2*(n:ℝ)^2))/4

theorem mellinModePhaseCoordinate_eq_reference {a n : ℕ}
    (ha : 0<a) (hn : 0<n) (t : ℝ) :
    mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t=4*(t-mellinReferenceTime a n) := by
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hZ : 0<(n:ℝ)^2*Real.pi := by positivity
  rw [phaseCoordinate_affine ha hZ]
  unfold mellinModePhaseCoordinate mellinReferenceTime
  rw [mul_zero,Real.exp_zero,mul_one]
  have E : (n:ℝ)^2*Real.pi/((a:ℝ)*(2/Real.pi))=
    (2*(a:ℝ)/(Real.pi^2*(n:ℝ)^2))⁻¹ := by
    field_simp [Real.pi_ne_zero,haR.ne',hnR.ne']
  rw [E,Real.log_inv]
  ring

/-- The selected mode band lies a full unit inside the chosen time
range. This range depends on the chosen universal upper mode scale η,
not on the rank or a slowly moving center. -/
theorem mellin_reference_time_band {η : ℝ} (hη : 0<η) {a n : ℕ}
    (ha : 0<a) (hn : 0<n)
    (hN : η*Real.exp (-20)*Real.sqrt (a:ℝ)≤n)
    (hM : (n:ℝ)≤η*Real.sqrt (a:ℝ)) :
    let t₀ := Real.log (2/(Real.pi^2*η^2))/4
    t₀≤mellinReferenceTime a n ∧ mellinReferenceTime a n≤t₀+10 := by
  intro t₀
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hS : 0≤Real.sqrt (a:ℝ) := by positivity
  have HP : 0<2/(Real.pi^2*η^2) := by positivity [Real.pi_pos]
  have HG : 0<2*(a:ℝ)/(Real.pi^2*(n:ℝ)^2) := by positivity [Real.pi_pos]
  have Hup : (n:ℝ)^2≤η^2*(a:ℝ) := by
    calc
      _ ≤ (η*Real.sqrt (a:ℝ))^2 := pow_le_pow_left₀ hnR.le hM 2
      _ = _ := by rw [mul_pow,Real.sq_sqrt haR.le]
  have Hdown : η^2*(a:ℝ)*Real.exp (-40)≤(n:ℝ)^2 := by
    calc
      _ = (η*Real.exp (-20)*Real.sqrt (a:ℝ))^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt haR.le,← Real.exp_nat_mul]
        norm_num
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hN 2
  have H₁ : 2/(Real.pi^2*η^2)≤2*(a:ℝ)/(Real.pi^2*(n:ℝ)^2) := by
    apply (div_le_div_iff₀ (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])).mpr
    nlinarith only [mul_le_mul_of_nonneg_left Hup (show 0≤2*Real.pi^2 by positivity)]
  have H₂ : 2*(a:ℝ)/(Real.pi^2*(n:ℝ)^2)≤Real.exp 40*(2/(Real.pi^2*η^2)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])).mpr
    have J := mul_le_mul_of_nonneg_left Hdown (show 0≤2*Real.pi^2*Real.exp 40 by positivity)
    have E : Real.exp 40*Real.exp (-40)=1 := by rw [← Real.exp_add]; norm_num
    have J' : (2*Real.pi^2*η^2*(a:ℝ))*(Real.exp 40*Real.exp (-40))≤
        (Real.exp 40*2)*(Real.pi^2*(n:ℝ)^2) := by
      convert J using 1 <;> ring
    rw [E,mul_one] at J'
    linarith only [J']
  unfold t₀ mellinReferenceTime
  refine ⟨by linarith only [Real.log_le_log HP H₁],?_⟩
  have H := Real.log_le_log HG H₂
  rw [Real.log_mul (Real.exp_pos _).ne' HP.ne',Real.log_exp] at H
  linarith only [H]

/-- Both endpoints of the true window exist, and its length is enough
for the later sign-count theorem. The role of time variation of the
center is only the checked ≤1 Lipschitz inequality. -/
theorem exists_mellinModeWindow_interval {a n : ℕ} {t₀ T : ℝ} {xStar : ℝ → ℝ}
    (ha : 0<a) (hn : 0<n)
    (hRef : t₀+1≤mellinReferenceTime a n ∧ mellinReferenceTime a n≤T-1)
    (hCenter : ∀ t∈Icc t₀ T, |xStar t|≤1/4)
    (hMove : ∀ s∈Icc t₀ T, ∀ t∈Icc t₀ T, |xStar t-xStar s|≤|t-s|) :
    ∃ l∈Ioo t₀ T, ∃ u∈Ioo t₀ T, l<u ∧
      Icc l u⊆mellinModeWindow a n xStar ∧ 1/(5*(n:ℝ))≤u-l := by
  let h (t : ℝ) := mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t-xStar t
  let c := 1/(2*(n:ℝ))
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast (show 1≤n from hn)
  have hc : 0<c := by unfold c; positivity
  have hc₁ : c≤1/2 := by
    unfold c
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hn₁])
  have hTT : t₀<T := by linarith only [hRef.1,hRef.2]
  have hLmem : t₀∈Icc t₀ T := left_mem_Icc.mpr hTT.le
  have hUm : T∈Icc t₀ T := right_mem_Icc.mpr hTT.le
  have hLL : h t₀< -c := by
    have H := (abs_le.mp (hCenter t₀ hLmem)).1
    unfold h
    rw [mellinModePhaseCoordinate_eq_reference ha hn]
    linarith only [hRef.1,H,hc₁]
  have hUU : c<h T := by
    have H := (abs_le.mp (hCenter T hUm)).2
    unfold h
    rw [mellinModePhaseCoordinate_eq_reference ha hn]
    linarith only [hRef.2,H,hc₁]
  have hLip : LipschitzOnWith 1 xStar (Icc t₀ T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simp only [NNReal.coe_one,one_mul]
    simpa only [Real.dist_eq,abs_sub_comm] using hMove x hx y hy
  have hCont : ContinuousOn h (Icc t₀ T) := by
    have E : h=fun t => 4*(t-mellinReferenceTime a n)-xStar t := by
      funext t
      exact congrArg (fun v : ℝ => v-xStar t) (mellinModePhaseCoordinate_eq_reference ha hn t)
    rw [E]
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).sub hLip.continuousOn
  have hSep (s t : ℝ) (hs : s∈Icc t₀ T) (ht : t∈Icc t₀ T) (hst : s<t) :
      3*(t-s)≤h t-h s ∧ h t-h s≤5*(t-s) := by
    have H := corrected_time_separation_of_lipschitz hMove s hs t ht hst
    unfold h
    rw [mellinModePhaseCoordinate_eq_reference ha hn,mellinModePhaseCoordinate_eq_reference ha hn]
    constructor <;> linarith only [H.1,H.2]
  have HM : StrictMonoOn h (Icc t₀ T) := by
    intro s hs t ht hst
    have H := (hSep s t hs ht hst).1
    linarith only [H,hst]
  let endpt := intermediate_value_Icc hTT.le hCont
  obtain ⟨l,hl,Hl⟩ := endpt (show -c∈Icc (h t₀) (h T) from ⟨hLL.le,by linarith only [hc,hUU]⟩)
  obtain ⟨u,hu,Hu⟩ := endpt (show c∈Icc (h t₀) (h T) from ⟨by linarith only [hLL,hc],hUU.le⟩)
  have hlu : l<u := by
    by_contra! K
    have HH := HM.monotoneOn hu hl K
    rw [Hl,Hu] at HH
    linarith only [HH,hc]
  have hl0 : t₀<l := by
    rcases hl.1.lt_or_eq with h|h
    · exact h
    · rw [← h] at Hl
      linarith only [Hl,hLL]
  have hu0 : u<T := by
    rcases hu.2.lt_or_eq with h|h
    · exact h
    · rw [h] at Hu
      linarith only [Hu,hUU]
  refine ⟨l,⟨hl0,hlu.trans hu0⟩,u,⟨hl0.trans hlu,hu0⟩,hlu,?_,?_⟩
  · intro t ht
    have ht' : t∈Icc t₀ T := ⟨hl.1.trans ht.1,ht.2.trans hu.2⟩
    have J := HM.monotoneOn hl ht' ht.1
    have K := HM.monotoneOn ht' hu ht.2
    rw [Hl] at J
    rw [Hu] at K
    exact abs_le.mpr ⟨J,K⟩
  · have H := (hSep l u hl hu hlu).2
    rw [Hl,Hu] at H
    unfold c at H
    have E : (1:ℝ)/(5*(n:ℝ))=(1/(2*(n:ℝ)) - -(1/(2*(n:ℝ))))/5 := by ring
    rw [E]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [H])

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellin_reference_time_band
#print axioms Nuttall.LimitTwo.exists_mellinModeWindow_interval
