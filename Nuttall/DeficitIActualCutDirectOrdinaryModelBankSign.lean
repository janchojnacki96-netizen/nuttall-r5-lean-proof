import Nuttall.DeficitILensCommonCollar

namespace Nuttall.DeficitI.LensCommonCollar
open Complex Metric Set Filter LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology

/-- Ordinary full-filter sign of true bank imaginary parts near a
regular actual negative-axis point. Only the point and nearby literal
cut must fit the physical chart, not the crude condition V*t<R. -/
theorem Chart.ordinary_model_sign_near_actual_cut_no_radial_margin
    {Q : Scales} {A k : ℂ} {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : Chart Q A F FPrime FSecond Z ZPrime σ)
    {χ : ℝ→ℝ} (hk : k∈ball A Q.R) (hx : k.re=χ k.im)
    (hχ : ContinuousAt χ k.im) {t : ℝ} (ht : 0<t) (htS : t<Q.S)
    (hkZ : k=Z (-(t:ℂ)))
    (hAxis : ∀ᶠ y in 𝓝 k.im, (F (graphPoint χ y)).im=0) :
    ∀ᶠ w in 𝓝 k,
      (w.re<χ w.im → (-σ)*(F w).im<0) ∧
      (χ w.im<w.re → 0<(-σ)*(F w).im) := by
  let p := -(t:ℂ)
  have hp : p∈ball (0:ℂ) Q.S := by
    simpa only [p,mem_ball,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.le] using htS
  have hμ : Q.μ≤(-σ)*(FPrime k).im := by
    rw [hkZ]
    apply transverse_center_lower_of_inverse (D.inverse p (ball_subset_closedBall hp)).2 Q.my_pos Q.V_pos
    · simpa only [Complex.neg_im,neg_mul_neg] using D.vertical (ball_subset_closedBall hp)
    · exact D.inverse_speed hp
  let v : ℂ→ℝ := fun z => (-σ)*(FPrime z).im
  have hVc : ContinuousAt v k :=
    continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
      (D.forward k (ball_subset_closedBall hk)).2.2.1.continuousAt)
  have hnb : {z : ℂ | z∈ball A Q.R ∧ Q.μ/2 < v z} ∈ 𝓝 k := by
    have hφ : ∀ᶠ z in 𝓝 k, Q.μ/2 < v z :=
      (continuousAt_const.eventually_lt hVc (by
        change Q.μ/2 < (-σ)*(FPrime k).im
        linarith only [hμ,Q.μ_pos]))
    have hOpen : ∀ᶠ z in 𝓝 k, z∈ball A Q.R := isOpen_ball.mem_nhds hk
    exact hOpen.and hφ
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hnb
  let base := fun w : ℂ => graphPoint χ w.im
  have hb0 : base k=k := by
    apply Complex.ext
    · simpa only [base,graphPoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.I_re,Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] using hx.symm
    · simp [base,graphPoint,Complex.add_im,Complex.mul_im]
  have hbC : ContinuousAt base k := by
    have hi : ContinuousAt Complex.im k := Complex.continuous_im.continuousAt
    have h1 : ContinuousAt (fun w : ℂ => (χ w.im:ℂ)) k :=
      Complex.continuous_ofReal.continuousAt.comp (hχ.comp hi)
    have h2 : ContinuousAt (fun w : ℂ => (w.im:ℂ)) k :=
      Complex.continuous_ofReal.continuousAt.comp hi
    exact h1.add (h2.mul continuousAt_const)
  have hbN : ∀ᶠ w in 𝓝 k, base w∈ball k (r/4) :=
    hbC (isOpen_ball.mem_nhds (show base k∈ball k (r/4) by
      rw [hb0]; exact mem_ball_self (by linarith only [hr])))
  have hi : Tendsto Complex.im (𝓝 k) (𝓝 k.im) := Complex.continuous_im.continuousAt
  have hAxis' : ∀ᶠ w in 𝓝 k, (F (base w)).im=0 := hi hAxis
  filter_upwards [hbN, isOpen_ball.mem_nhds (mem_ball_self (by linarith only [hr] : 0<r/4)),
    hAxis'] with w hwB hwN hw0
  have hwBd : ‖base w-k‖<r/4 := by simpa only [mem_ball,dist_eq_norm] using hwB
  have hwNd : ‖w-k‖<r/4 := by simpa only [mem_ball,dist_eq_norm] using hwN
  let P : ℝ→ℂ := fun x => (x:ℂ)+(w.im:ℂ)*I
  let x₀ := χ w.im
  let ψ : ℝ→ℝ := fun x => (-σ)*(F (P x)).im
  have hP₀ : P x₀=base w := rfl
  have hPw : P w.re=w := by
    apply Complex.ext <;> simp [P,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hdist : |w.re-x₀|<r/2 := by
    have hrB : (w-base w).re=w.re-x₀ := by
      rw [←hP₀,Complex.sub_re]
      simp [P,Complex.add_re,Complex.mul_re]
    have HH : |w.re-x₀|≤‖w-base w‖ := by rw [←hrB]; exact Complex.abs_re_le_norm _
    have HT := norm_add_le (w-k) (k-base w)
    rw [sub_add_sub_cancel,norm_sub_rev k (base w)] at HT
    linarith only [HH,HT,hwBd,hwNd]
  have hSegment {x y : ℝ} (hxy : x≤y)
      (hx : x = x₀ ∧ y = w.re ∨ x = w.re ∧ y = x₀) (v : ℝ) (hv : v∈Icc x y) :
      P v∈ball k r := by
    have huv : |v-x₀|≤|w.re-x₀| := by
      rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hv.1),abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact sub_le_sub_right hv.2 _
      · rw [abs_of_nonpos (sub_nonpos.mpr hv.2),abs_of_nonpos (sub_nonpos.mpr hxy)]
        linarith only [hv.1]
    have hEq : ‖P v-base w‖=|v-x₀| := by
      rw [←hP₀]
      have hC : P v-P x₀ = ((v-x₀:ℝ):ℂ) := by dsimp [P]; push_cast; ring
      rw [hC,Complex.norm_real,Real.norm_eq_abs]
    have hTri := norm_add_le (P v-base w) (base w-k)
    rw [sub_add_sub_cancel,hEq] at hTri
    rw [mem_ball,dist_eq_norm]
    linarith only [hTri,huv,hdist,hwBd,hr]
  have hRate (x y : ℝ) (hxy : x≤y)
      (hx : x=x₀ ∧ y=w.re ∨ x=w.re ∧ y=x₀) :
      (Q.μ/2)*(y-x)≤ψ y-ψ x := by
    have hD (v : ℝ) (hv : v∈Icc x y) :
        HasDerivAt ψ ((-σ)*(FPrime (P v)).im) v := by
      have hc : HasDerivAt (fun z : ℝ => (z:ℂ)) 1 v := by
        simpa only [Complex.ofReal_one] using (hasDerivAt_id' v).ofReal_comp
      have hShift : HasDerivAt P 1 v := hc.add_const ((w.im:ℂ)*I)
      have h := (D.forward _ (ball_subset_closedBall (hB (hSegment hxy hx v hv)).1)).1.comp v hShift
      have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt v h
      have hi' : HasDerivAt (fun x => (F (P x)).im) (FPrime (P v)).im v := by
        simpa only [P,Function.comp_def,Complex.imCLM_apply,mul_one] using hi
      exact hi'.const_mul (-σ)
    exact (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv
      (fun v hv => (hD v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hD v (interior_subset hv)).differentiableAt.differentiableWithinAt)
      (fun v hv => by rw [(hD v (interior_subset hv)).deriv]; exact (hB (hSegment hxy hx v (interior_subset hv))).2.le)
      x ⟨le_rfl,hxy⟩ y ⟨hxy,le_rfl⟩ hxy
  have hψ0 : ψ x₀=0 := by change (-σ)*(F (P x₀)).im=0; rw [hP₀,hw0,mul_zero]
  have hψw : ψ w.re=(-σ)*(F w).im := by change (-σ)*(F (P w.re)).im=_; rw [hPw]
  have hHalf : 0<Q.μ/2 := by linarith only [Q.μ_pos]
  constructor
  · intro he
    have h := hRate w.re x₀ he.le (Or.inr ⟨rfl,rfl⟩)
    rw [hψ0,hψw] at h
    linarith only [h,mul_pos hHalf (sub_pos.mpr he)]
  · intro he
    have h := hRate x₀ w.re he.le (Or.inl ⟨rfl,rfl⟩)
    rw [hψ0,hψw] at h
    linarith only [h,mul_pos hHalf (sub_pos.mpr he)]

end Nuttall.DeficitI.LensCommonCollar

#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.ordinary_model_sign_near_actual_cut_no_radial_margin
