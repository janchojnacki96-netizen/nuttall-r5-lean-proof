import Nuttall.PointWitnessComplexMomentEnvelope

namespace Nuttall

open Set Complex

/-- Continuity of the specific scaled theta moment on every closed
rectangle contained in the witness strip. -/
theorem continuousOn_witnessComplexMoment_rect (t L : ℝ) (s : ℕ) {a b h : ℝ}
    (hh : |h| ≤ 1/4) :
    ContinuousOn (witnessComplexMoment t L s) (Icc a b ×ℂ uIcc 0 h) := by
  let U := Icc a b ×ℂ uIcc 0 h
  let g (z : ℂ) := (t:ℂ)+z
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hmap : MapsTo g U {w | t+a ≤ w.re ∧ w.re ≤ t+b ∧ |w.im| ≤ 1/4} := by
    intro z hz
    obtain ⟨hr,hi⟩ := Complex.mem_reProdIm.mp hz
    change min 0 h ≤ z.im ∧ z.im ≤ max 0 h at hi
    have H₁ : -|h| ≤ min 0 h := le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)
    have H₂ : max 0 h ≤ |h| := max_le (abs_nonneg _) (le_abs_self _)
    have hzi : |z.im| ≤ |h| := abs_le.mpr ⟨H₁.trans hi.1,hi.2.trans H₂⟩
    change _ ≤ (g z).re ∧ (g z).re ≤ _ ∧ |(g z).im| ≤ _
    simp only [g,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]
    exact ⟨add_le_add_right hr.1 _,add_le_add_right hr.2 _,hzi.trans hh⟩
  have hφ := (continuousOn_phiWitnessComplex_rect (t+a) (t+b)).comp hg.continuousOn hmap
  exact hφ.mul (by fun_prop)

theorem analyticOnNhd_witnessComplexMoment_strip (t L : ℝ) (s : ℕ) :
    AnalyticOnNhd ℂ (witnessComplexMoment t L s) {z | |z.im| < 1/4} := by
  intro z hz
  change |z.im| < (1/4:ℝ) at hz
  have hg : AnalyticAt ℂ (fun w : ℂ => (t:ℂ)+w) z := by fun_prop
  have hmem : (t:ℂ)+z ∈ {w : ℂ | |w.im| < 1/4} := by
    change |((t:ℂ)+z).im| < (1/4:ℝ)
    simpa only [Complex.add_im,Complex.ofReal_im,zero_add] using hz
  exact ((analyticOnNhd_phiWitnessComplex _ hmem).comp hg).mul (by fun_prop)

/-- A bound for the vertical edges at both signs x=±R, after shifting
the origin by the actual point t. -/
theorem witness_complexMoment_vertical_le
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L x y R : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L) (hL' : L ≤ 256)
    (hy : |y| ≤ 1/4) (hx : |x| = R) (hR : 4 ≤ R) (s : ℕ) :
    ‖witnessComplexMoment t L s ((x:ℂ)+(y:ℂ)*I)‖ ≤
      (228*Real.exp (-60000+L*(t+1/4)+t))*Real.exp (-R) := by
  have hshift : |x| ≤ |t+x|+t := by
    simpa only [show t+x+-t=x by ring,abs_neg,abs_of_nonneg ht] using abs_add_le (t+x) (-t)
  have hv : 3 ≤ |t+x| := by linarith only [hshift,hx,hR,ht']
  let z : ℂ := (x:ℂ)+(y:ℂ)*I
  have hzr : z.re = x := by simp [z,Complex.add_re,Complex.mul_re]
  have hzi : z.im = y := by simp [z,Complex.add_im,Complex.mul_im]
  have H := witness_complexMoment_exterior_le hpar ht hL hL' s (z:=z)
    (by rwa [hzi]) (by rwa [hzr])
  refine H.trans ?_
  rw [hzr]
  calc
    _ ≤ (228*Real.exp (-60000+L*(t+1/4)))*Real.exp (t-R) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hshift,hx])) (by positivity)
    _ = _ := by
      rw [sub_eq_add_neg,Real.exp_add (t) (-R),Real.exp_add (-60000+L*(t+1/4)) t]
      ring

#print axioms analyticOnNhd_witnessComplexMoment_strip
#print axioms witness_complexMoment_vertical_le

end Nuttall
