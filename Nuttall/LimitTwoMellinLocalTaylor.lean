import Nuttall.LimitTwoMellinPhaseDeriv
import Nuttall.LimitTwoSaddleTaylor
import Mathlib.Analysis.Complex.RealDeriv

/-! Actual Taylor and curvature inputs of the Gaussian saddle theorem
on a small vertical interval through the physical stationary point. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric
open scoped Topology

private theorem analyticAt_iteratedDeriv_aux {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j f) z := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private noncomputable def verticalTaylorDerivative (f : ℂ → ℂ) (w : ℂ) (j : ℕ) (u : ℝ) : ℂ :=
  iteratedDeriv j f (w+(u:ℂ)*Complex.I)*Complex.I^j

private theorem verticalTaylorDerivative_hasDerivAt {f : ℂ → ℂ} {w : ℂ} {u : ℝ} (j : ℕ)
    (h : AnalyticAt ℂ f (w+(u:ℂ)*Complex.I)) :
    HasDerivAt (verticalTaylorDerivative f w j) (verticalTaylorDerivative f w (j+1) u) u := by
  have hV := ((hasDerivAt_id (u:ℂ)).mul_const Complex.I).const_add w
  have H := ((analyticAt_iteratedDeriv_aux h j).differentiableAt.hasDerivAt).comp (u:ℂ) hV
  convert (H.mul_const (Complex.I^j)).comp_ofReal using 1
  · rfl
  · change iteratedDeriv (j+1) f (w+(u:ℂ)*Complex.I)*Complex.I^(j+1) =
      deriv (iteratedDeriv j f) (w+(u:ℂ)*Complex.I)*(1*Complex.I)*Complex.I^j
    rw [iteratedDeriv_succ,pow_succ]
    ring

/-- Taylor and real Gaussian domination for the real vertical contour
through an actual stationary point in the upper disk. This supplies
the phase inputs of the local Gaussian lemma, not the amplitude or
the off-saddle parts of the contour. -/
theorem eventually_mellinLocalTaylor_fixed_of_RR (T : ℝ) :
    ∃ R δ M : ℝ, 0<R ∧ 0<δ ∧ 0<M ∧
      ∀ᶠ q : ℕ in atTop,
        ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
          ∀ t∈Ioc (0:ℝ) T, ∀ x : ℝ, ∀ w ∈ closedBall mellinBaseUpperSaddle R,
            mellinPerturbedPhaseZ q t x w=0 →
            let f := mellinPerturbedPhase q t x
            let d := iteratedDeriv 2 f w/2
            Real.pi^2/512 ≤ d.re ∧
            ∀ y : ℝ, |y|≤δ →
              let φ := f (w+(y:ℂ)*Complex.I)-f w
              ‖φ+d*(y:ℂ)^2‖ ≤ M*|y|^3 ∧ φ.re ≤ -(Real.pi^2/1024)*y^2 := by
  obtain ⟨R₀,M,hR₀,hM,H⟩ := eventually_mellinPerturbedPhase_curvature_and_third_fixed_of_RR T
  let κ₀ := Real.pi^2/256
  have hκ₀ : 0<κ₀ := by unfold κ₀; positivity [Real.pi_pos]
  let c := mellinSaddleHeight/2
  let R := min (R₀/2) (c/4)
  let κ := κ₀/2
  let δ := min R (κ/(2*M))
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  have hR : 0<R := lt_min (half_pos hR₀) (by positivity)
  have hκ : 0<κ := half_pos hκ₀
  have hδ : 0<δ := lt_min hR (by positivity)
  refine ⟨R,δ,M,hR,hδ,hM,?_⟩
  filter_upwards [H,eventually_thetaJacobiRootStrip_scaled_of_RR T c hc,eventually_criticalFloor_bounds]
    with q HQ HS HF r hr hRR t ht x w hw hCrit f d
  have ha : 0 < (criticalWindowRadius q:ℝ) := by
    exact_mod_cast (show 0 < criticalWindowRadius q from zero_lt_one.trans_le HF.2.2.1)
  have Hgeo (y : ℝ) (hy : |y|≤δ) :
      w+(y:ℂ)*Complex.I ∈ closedBall mellinBaseUpperSaddle R₀ ∧
      c≤|(w+(y:ℂ)*Complex.I).im| := by
    let z := w+(y:ℂ)*Complex.I
    have hI : ‖z-w‖≤δ := by
      simp only [z,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs]
      exact hy
    have hW : ‖w-mellinBaseUpperSaddle‖≤R := by rw [← dist_eq_norm]; exact hw
    have hA : ‖z-mellinBaseUpperSaddle‖≤2*R :=
      (norm_sub_le_norm_sub_add_norm_sub z w mellinBaseUpperSaddle).trans
        (by linarith only [hI,hW,min_le_left R (κ/(2*M))])
    have H₁ : 2*R≤R₀ := by linarith only [min_le_left (R₀/2) (c/4)]
    have H₂ : 2*R≤c/2 := by linarith only [min_le_right (R₀/2) (c/4)]
    have HI : mellinBaseUpperSaddle.im-z.im≤ c/2 := by
      calc
        _ ≤ |mellinBaseUpperSaddle.im-z.im| := le_abs_self _
        _ ≤ ‖mellinBaseUpperSaddle-z‖ := by
          rw [← Complex.sub_im]
          exact Complex.abs_im_le_norm _
        _ ≤ _ := by rw [norm_sub_rev]; exact hA.trans H₂
    have HE : mellinBaseUpperSaddle.im=2*c := by rw [mellinBaseUpperSaddle_im]; unfold c; ring
    exact ⟨by rw [mem_closedBall,dist_eq_norm]; exact hA.trans H₁,
      by linarith only [HE,HI,hc,le_abs_self z.im]⟩
  have HA (y : ℝ) (hy : |y|≤δ) : AnalyticAt ℂ f (w+(y:ℂ)*Complex.I) :=
    analyticAt_mellinPerturbedPhase_of_margin hc ha (Hgeo y hy).2 (HS r hr hRR t ht)
  have H0 : c≤|w.im| := by simpa using (Hgeo 0 (by simpa using hδ.le)).2
  have hDW : κ₀≤(iteratedDeriv 2 f w).re := (HQ r hr hRR t ht x w
    (by simpa using (Hgeo 0 (by simpa using hδ.le)).1)).1
  have hDR : κ≤d.re := by
    change κ ≤ (iteratedDeriv 2 f w/2).re
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
    exact (div_le_div_of_nonneg_right hDW (show (0:ℝ)≤2 by norm_num))
  refine ⟨?_,?_⟩
  · convert hDR using 1 <;> unfold κ κ₀ <;> ring
  intro y hy φ
  let g (y : ℝ) := f (w+(y:ℂ)*Complex.I)-f w
  let g₁ := verticalTaylorDerivative f w 1
  let g₂ := verticalTaylorDerivative f w 2
  let g₃ := verticalTaylorDerivative f w 3
  have HX (u : ℝ) (hu : u∈Icc (-δ) δ) : |u|≤δ := abs_le.mpr hu
  have h1 (u : ℝ) (hu : u∈Icc (-δ) δ) : HasDerivAt g (g₁ u) u := by
    have H := (verticalTaylorDerivative_hasDerivAt 0 (HA u (HX u hu))).sub_const (f w)
    convert H using 1
    funext v
    simp [g,verticalTaylorDerivative]
  have h2 (u : ℝ) (hu : u∈Icc (-δ) δ) : HasDerivAt g₁ (g₂ u) u :=
    verticalTaylorDerivative_hasDerivAt 1 (HA u (HX u hu))
  have h3 (u : ℝ) (hu : u∈Icc (-δ) δ) : HasDerivAt g₂ (g₃ u) u :=
    verticalTaylorDerivative_hasDerivAt 2 (HA u (HX u hu))
  have hB (u : ℝ) (hu : u∈Icc (-δ) δ) : ‖g₃ u‖≤M := by
    unfold g₃ verticalTaylorDerivative
    rw [norm_mul,norm_pow,Complex.norm_I,one_pow,mul_one]
    exact (HQ r hr hRR t ht x _ (Hgeo u (HX u hu)).1).2
  have hG₀ : g 0=0 := by simp [g]
  have hG₁ : g₁ 0=0 := by
    unfold g₁ verticalTaylorDerivative
    simp only [Complex.ofReal_zero,zero_mul,add_zero,iteratedDeriv_one,pow_one]
    rw [(hasDerivAt_mellinPerturbedPhase hc ha H0 (fun ρ hρ =>
      (HS r hr hRR t ht ρ hρ).trans (by linarith only [mul_pos ha hc]))).deriv,hCrit,zero_mul]
  have hG₂ : g₂ 0=-(iteratedDeriv 2 f w) := by
    simp [g₂,verticalTaylorDerivative,Complex.I_sq]
  have HT := complex_vertical_taylor_cubic hδ.le hM.le h1 h2 h3 hB hy
  rw [hG₀,hG₁,hG₂,sub_zero,zero_mul,sub_zero] at HT
  have HT' : ‖φ+d*(y:ℂ)^2‖≤M*|y|^3 := by
    change ‖g y+d*(y:ℂ)^2‖≤_
    convert HT using 1
    congr 1
    unfold d
    ring
  refine ⟨HT',?_⟩
  have Eκ : κ/2=Real.pi^2/1024 := by unfold κ κ₀; ring
  rw [← Eκ]
  refine complex_saddle_taylor_curvature hκ.le hDR
    (err:=φ+d*(y:ℂ)^2) (by ring) HT' ?_
  have HE := (le_div_iff₀ (mul_pos (by norm_num) hM)).mp (hy.trans (min_le_right ..))
  linarith only [HE]

/-- Same local Taylor result using an abstract positive curvature. -/
theorem eventually_mellinLocalTaylor_of_RR (T : ℝ) :
    ∃ R δ κ M : ℝ, 0<R ∧ 0<δ ∧ 0<κ ∧ 0<M ∧
      ∀ᶠ q : ℕ in atTop,
        ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
          ∀ t∈Ioc (0:ℝ) T, ∀ x : ℝ, ∀ w ∈ closedBall mellinBaseUpperSaddle R,
            mellinPerturbedPhaseZ q t x w=0 →
            let f := mellinPerturbedPhase q t x
            let d := iteratedDeriv 2 f w/2
            κ ≤ d.re ∧
            ∀ y : ℝ, |y|≤δ →
              let φ := f (w+(y:ℂ)*Complex.I)-f w
              ‖φ+d*(y:ℂ)^2‖ ≤ M*|y|^3 ∧ φ.re ≤ -(κ/2)*y^2 := by
  obtain ⟨R,δ,M,hR,hδ,hM,H⟩ := eventually_mellinLocalTaylor_fixed_of_RR T
  let κ : ℝ := Real.pi^2/512
  have hκ : 0<κ := by unfold κ; positivity [Real.pi_pos]
  refine ⟨R,δ,κ,M,hR,hδ,hκ,hM,?_⟩
  filter_upwards [H] with q HQ r hr hRR t ht x w hw Hstat f d
  have E : κ/2=Real.pi^2/1024 := by unfold κ; ring
  simpa only [E] using HQ r hr hRR t ht x w hw Hstat

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_mellinLocalTaylor_of_RR
