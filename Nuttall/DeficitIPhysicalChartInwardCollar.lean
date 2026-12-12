import Nuttall.DeficitIPhysicalChartOutwardAxis
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quantitative physical negative-ray overlap

The real parameter t increases into the physical strip on Z(-t).
The vertical graph uses inward height y = σ (Im A - Im Z(-t)).
Unlike the qualitative identification with the zero curve, this
module gives uniform positive signed derivatives, an actual inverse
on a fixed height range, and explicit bounds for its horizontal
first and second derivatives.
-/

noncomputable section

open Set Metric Complex Filter Function
open scoped Topology ComplexConjugate

namespace Nuttall.DeficitI

def physicalInwardAccel (dlo K : ℝ) : ℝ :=
  1+K/((8/9)*dlo)^3

def physicalInwardRadius (s dlo dhi K μ : ℝ) : ℝ :=
  let B := physicalInwardAccel dlo K
  min (s/2) (min ((μ*dhi⁻¹)/(2*B)) (dhi⁻¹/(4*B)))

/-- The modeled analytic curve also exists on a small open interval
through the tip. Only its nonnegative parameters form the inward
negative ray; the ambient open interval supplies full derivatives at
the endpoints of the compact collar. -/
structure PhysicalInwardRayData
    (γ v w : ℝ → ℂ) (A : ℂ) (σ T mx my V B : ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  radius_pos : 0 < T
  x_pos : 0 < mx
  y_pos : 0 < my
  speed_pos : 0 < V
  accel_nonneg : 0 ≤ B
  anchor : γ 0 = A
  deriv : ∀ t ∈ Ioo (-T) T, HasDerivAt γ (v t) t
  second : ∀ t ∈ Ioo (-T) T, HasDerivAt v (w t) t
  second_cont : ∀ t ∈ Ioo (-T) T, ContinuousAt w t
  horizontal : ∀ t ∈ Ioo (-T) T, mx ≤ (v t).re
  vertical : ∀ t ∈ Ioo (-T) T, my ≤ -σ*(v t).im
  speed : ∀ t ∈ Ioo (-T) T, ‖v t‖ ≤ V
  accel : ∀ t ∈ Ioo (-T) T, ‖w t‖ ≤ B

private theorem physicalInward_neg_real_deriv {F : ℂ → ℂ} {a : ℂ} {t : ℝ}
    (h : HasDerivAt F a (-(t:ℂ))) :
    HasDerivAt (fun x : ℝ => F (-(x:ℂ))) (-a) t := by
  have H : HasDerivAt (fun y : ℝ => F (y:ℂ)) a (-t) :=
    (show HasDerivAt F a (((-t:ℝ):ℂ)) from by
      simpa only [Complex.ofReal_neg] using h).comp_ofReal
  simpa only [Complex.ofReal_neg,id_eq,one_smul,neg_smul,Function.comp_def] using
    H.scomp t ((hasDerivAt_id' t).neg)

/-- Inverse-chart acceleration controls the drift of the *oriented*
velocity, not just its norm. The tiny horizontal margin may be much
smaller than the generic 1/8 relative inverse tolerance. -/
theorem physicalEndpointInverseCertificate_inward_ray
    {A : ℂ} {L : ℂ → ℂ} {r s dlo dhi K μ σ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    (hs : 0 < s) (hlo : 0 < dlo) (hhi : 0 < dhi) (hK : 0 ≤ K) (hμ : 0 < μ)
    (hσ : σ = 1 ∨ σ = -1)
    (hx : μ*dhi⁻¹ ≤ (-D.Z₁ 0).re)
    (hy : ‖D.Z₁ 0‖/2 ≤ (((starRingEnd ℂ) (-(σ:ℂ)*I))*(-D.Z₁ 0)).re) :
    let T := physicalInwardRadius s dlo dhi K μ
    let B := physicalInwardAccel dlo K
    let V := ((8/9)*dlo)⁻¹
    PhysicalInwardRayData (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ)))
      (fun t => D.Z₂ (-(t:ℂ))) A σ T (μ*dhi⁻¹/2) (dhi⁻¹/4) V B := by
  intro T B V
  have hB : 0 < B := by unfold B physicalInwardAccel; positivity
  have hV : 0 < V := by unfold V; positivity
  have hT : 0 < T := by unfold T physicalInwardRadius; positivity
  have htS : T ≤ s/2 := min_le_left _ _
  have htX : T ≤ μ*dhi⁻¹/(2*B) := (min_le_right _ _).trans (min_le_left _ _)
  have htY : T ≤ dhi⁻¹/(4*B) := (min_le_right _ _).trans (min_le_right _ _)
  have htm (t : ℝ) (ht : t ∈ Ioo (-T) T) : -(t:ℂ) ∈ ball (0:ℂ) s := by
    have H := abs_lt.mpr ht
    simpa [mem_ball_iff_norm,Complex.norm_real] using H.trans_le (show T ≤ s by linarith)
  have hnorm (p : ℂ) (hp : p ∈ closedBall (0:ℂ) s) : ‖D.Z₂ p‖ ≤ B :=
    (D.secondBound p hp).trans (by unfold B physicalInwardAccel; linarith)
  have hdiff (t : ℝ) (ht : t ∈ Ioo (-T) T) :
      ‖D.Z₁ (-(t:ℂ))-D.Z₁ 0‖ ≤ B*|t| := by
    have H := (convex_closedBall (0:ℂ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun p hp => ((D.second p hp).1).hasDerivWithinAt) hnorm
      (mem_closedBall_self hs.le) (ball_subset_closedBall (htm t ht))
    simpa using H
  have hy0 : dhi⁻¹/2 ≤ σ*(D.Z₁ 0).im := by
    refine (div_le_div_of_nonneg_right D.centerSpeedLower (by norm_num)).trans (hy.trans_eq ?_)
    simp [Complex.mul_re,Complex.mul_im,Complex.neg_re]
  have hZa₂ (p : ℂ) (hp : p ∈ ball (0:ℂ) s) : AnalyticAt ℂ D.Z₂ p := by
    have e₁ : deriv D.Z =ᶠ[𝓝 p] D.Z₁ := by
      filter_upwards [isOpen_ball.mem_nhds hp] with q hq
      exact (D.first q (ball_subset_closedBall hq)).1.deriv
    have e₂ : deriv D.Z₁ =ᶠ[𝓝 p] D.Z₂ := by
      filter_upwards [isOpen_ball.mem_nhds hp] with q hq
      exact (D.second q (ball_subset_closedBall hq)).1.deriv
    exact (((D.analytic p (ball_subset_closedBall hp)).deriv.congr e₁).deriv).congr e₂
  refine ⟨hσ,hT,by positivity,by positivity,hV,hB.le,by simpa using D.zero,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro t ht
    exact physicalInward_neg_real_deriv (D.first _ (ball_subset_closedBall (htm _ ht))).1
  · intro t ht
    have H := (physicalInward_neg_real_deriv (D.second _ (ball_subset_closedBall (htm _ ht))).1).neg
    change HasDerivAt (fun x : ℝ => -D.Z₁ (-(x:ℂ))) (-(-D.Z₂ (-(t:ℂ)))) t at H
    rwa [neg_neg] at H
  · intro t ht
    have hneg : ContinuousAt (fun x : ℝ => -(x:ℂ)) t := by fun_prop
    exact (hZa₂ _ (htm t ht)).continuousAt.comp (f := fun x : ℝ => -(x:ℂ)) hneg
  · intro t ht
    have hsmall : B*|t| ≤ μ*dhi⁻¹/2 := by
      have H := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
        ((abs_lt.mpr ht).le.trans htX)
      nlinarith only [H]
    have hb := (Complex.abs_re_le_norm _).trans ((hdiff t ht).trans hsmall)
    rw [Complex.sub_re] at hb
    rw [Complex.neg_re] at hx ⊢
    linarith only [hx,(abs_le.mp hb).2]
  · intro t ht
    have hsmall : B*|t| ≤ dhi⁻¹/4 := by
      have H := (le_div_iff₀ (show 0 < 4*B by positivity)).mp
        ((abs_lt.mpr ht).le.trans htY)
      nlinarith only [H]
    have hb := (Complex.abs_im_le_norm _).trans ((hdiff t ht).trans hsmall)
    rw [Complex.sub_im] at hb
    rw [Complex.neg_im]
    rcases hσ with hsign | hsign <;> rw [hsign] at hy0 ⊢ <;>
      linarith only [hy0,(abs_le.mp hb).1,(abs_le.mp hb).2]
  · intro t ht
    rw [norm_neg]
    have hp := htm t ht
    apply ((D.first _ (ball_subset_closedBall hp)).1).le_of_lip' hV.le
    filter_upwards [isOpen_ball.mem_nhds hp] with p hp'
    rw [← div_eq_inv_mul]
    exact (D.distortion _ (ball_subset_closedBall hp) _ (ball_subset_closedBall hp')).2
  · intro t ht
    exact hnorm _ (ball_subset_closedBall (htm t ht))

/-- Height coordinate measured from the tip into the physical strip. -/
def physicalInwardHeight (γ : ℝ → ℂ) (A : ℂ) (σ : ℝ) (t : ℝ) : ℝ :=
  σ*(A.im-(γ t).im)

/-- A genuine physical graph over a fixed height range, with
quantitative C² bounds and exact inverse on the modeled open collar. -/
structure PhysicalInwardGraphCertificate
    (γ v w : ℝ → ℂ) (A : ℂ) (σ T mx my V B : ℝ) where
  index : ℝ → ℝ
  X : ℝ → ℝ
  X₁ : ℝ → ℝ
  X₂ : ℝ → ℝ
  index_zero : index 0 = 0
  horizontal_zero : X 0 = A.re
  index_mem : ∀ y ∈ Icc 0 (my*(T/2)), index y ∈ Icc 0 (T/2)
  right : ∀ y ∈ Icc 0 (my*(T/2)), physicalInwardHeight γ A σ (index y) = y
  left : ∀ t ∈ Ioo (-T) T, index (physicalInwardHeight γ A σ t) = t
  indexDerivative : ∀ y ∈ Icc 0 (my*(T/2)),
    HasStrictDerivAt index (-σ*(v (index y)).im)⁻¹ y
  point : ∀ y ∈ Icc 0 (my*(T/2)),
    γ (index y) = (X y:ℂ)+((A.im-σ*y:ℝ):ℂ)*I
  first : ∀ y ∈ Icc 0 (my*(T/2)), HasDerivAt X (X₁ y) y ∧
    X₁ y = (v (index y)).re / (-σ*(v (index y)).im) ∧ mx/V ≤ X₁ y ∧ X₁ y ≤ V/my
  second : ∀ y ∈ Icc 0 (my*(T/2)), HasDerivAt X₁ (X₂ y) y ∧ |X₂ y| ≤ 2*V*B/my^3
  second_cont : ContinuousOn X₂ (Icc 0 (my*(T/2)))
  horizontal_strictMono : StrictMonoOn X (Icc 0 (my*(T/2)))

/-- Invert the actual signed height on an ambient open interval and
restrict only after differentiation. This keeps both full derivatives
at the tip and both ends of the prescribed overlap. -/
theorem PhysicalInwardRayData.graph
    {γ v w : ℝ → ℂ} {A : ℂ} {σ T mx my V B : ℝ}
    (D : PhysicalInwardRayData γ v w A σ T mx my V B) :
    Nonempty (PhysicalInwardGraphCertificate γ v w A σ T mx my V B) := by
  let S := Ioo (-T) T
  let H := my*(T/2)
  let U := Icc (0:ℝ) H
  let Y := physicalInwardHeight γ A σ
  let Y₁ (t : ℝ) := -σ*(v t).im
  let Y₂ (t : ℝ) := -σ*(w t).im
  let X₀ (t : ℝ) := (γ t).re
  let X₀₁ (t : ℝ) := (v t).re
  let X₀₂ (t : ℝ) := (w t).re
  have hτ : 0 < T/2 := by have := D.radius_pos; positivity
  have hH : 0 < H := mul_pos D.y_pos hτ
  have hsub : Icc (0:ℝ) (T/2) ⊆ S := by
    intro x hx
    exact ⟨by linarith [hx.1,D.radius_pos], by linarith [hx.2,D.radius_pos]⟩
  have hY₀ : Y 0 = 0 := by simp [Y,physicalInwardHeight,D.anchor]
  have hY (t : ℝ) (ht : t ∈ S) : HasDerivAt Y (Y₁ t) t := by
    have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (D.deriv t ht)
    change HasDerivAt (fun x : ℝ => σ*(A.im-(γ x).im)) (-σ*(v t).im) t
    simpa only [Complex.imCLM_apply, Function.comp_def, mul_neg,neg_mul] using (H'.const_sub A.im).const_mul σ
  have hY₁ (t : ℝ) (ht : t ∈ S) : HasDerivAt Y₁ (Y₂ t) t := by
    have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (D.second t ht)
    simpa [Y₁,Y₂] using H'.const_mul (-σ)
  have hX (t : ℝ) (ht : t ∈ S) : HasDerivAt X₀ (X₀₁ t) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (D.deriv t ht)
  have hX₁ (t : ℝ) (ht : t ∈ S) : HasDerivAt X₀₁ (X₀₂ t) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (D.second t ht)
  have hYpos {t : ℝ} (ht : t ∈ S) : 0 < Y₁ t :=
    D.y_pos.trans_le (D.vertical t ht)
  have hYcont : ContinuousOn Y S := fun t ht => (hY t ht).continuousAt.continuousWithinAt
  have hYD : DifferentiableOn ℝ Y S := fun t ht =>
    (hY t ht).differentiableAt.differentiableWithinAt
  have hmon : StrictMonoOn Y S := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-T) T) hYcont
    intro x hx
    have ht := interior_subset hx
    rw [(hY x ht).deriv]
    exact hYpos ht
  have hlower : H ≤ Y (T/2) := by
    have h := (convex_Ioo (-T) T).mul_sub_le_image_sub_of_le_deriv hYcont
      (hYD.mono interior_subset)
      (fun t ht => by rw [(hY t (interior_subset ht)).deriv]; exact D.vertical t (interior_subset ht))
      0 (hsub ⟨le_rfl,hτ.le⟩) (T/2) (hsub ⟨hτ.le,le_rfl⟩) hτ.le
    simpa [H,hY₀] using h
  have hex (y : ℝ) (hy : y ∈ U) : ∃ t ∈ Icc (0:ℝ) (T/2), Y t = y := by
    have hh : y ∈ Icc (Y 0) (Y (T/2)) := by rw [hY₀]; exact ⟨hy.1,hy.2.trans hlower⟩
    exact intermediate_value_Icc hτ.le (hYcont.mono hsub) hh
  let ι := invFunOn Y S
  have hleft : LeftInvOn ι Y S := hmon.injOn.leftInvOn_invFunOn
  have hi₀ : ι 0 = 0 := by
    have h := hleft (hsub ⟨le_rfl,hτ.le⟩)
    rwa [hY₀] at h
  have hi (y : ℝ) (hy : y ∈ U) : ι y ∈ Icc (0:ℝ) (T/2) ∧ Y (ι y) = y := by
    obtain ⟨t,ht,heq⟩ := hex y hy
    have h := hleft (hsub ht)
    rw [heq] at h
    rw [h]
    exact ⟨ht,heq⟩
  have hYstrict (t : ℝ) (ht : t ∈ S) : HasStrictDerivAt Y (Y₁ t) t := by
    apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt _ (hY₁ t ht).continuousAt
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact hY x hx
  have hι (y : ℝ) (hy : y ∈ U) : HasStrictDerivAt ι (Y₁ (ι y))⁻¹ y := by
    obtain ⟨ht, heq⟩ := hi y hy
    have hts := hsub ht
    have hl : ∀ᶠ x in 𝓝 (ι y), ι (Y x) = x := by
      filter_upwards [isOpen_Ioo.mem_nhds hts] with x hx
      exact hleft hx
    have h := (hYstrict _ hts).to_local_left_inverse (hYpos hts).ne' hl
    rwa [heq] at h
  have hsAbs : |σ| = 1 := by rcases D.sign with hs | hs <;> simp [hs]
  have hσ2 : σ*σ = 1 := by rcases D.sign with hs | hs <;> rw [hs] <;> norm_num
  have hYupper {t : ℝ} (ht : t ∈ S) : Y₁ t ≤ V := by
    refine (le_abs_self _).trans ?_
    unfold Y₁
    rw [abs_mul,abs_neg,hsAbs,one_mul]
    exact (Complex.abs_im_le_norm _).trans (D.speed _ ht)
  have hXabs {t : ℝ} (ht : t ∈ S) : |X₀₁ t| ≤ V :=
    (Complex.abs_re_le_norm _).trans (D.speed _ ht)
  have hX₂abs {t : ℝ} (ht : t ∈ S) : |X₀₂ t| ≤ B :=
    (Complex.abs_re_le_norm _).trans (D.accel _ ht)
  have hY₂abs {t : ℝ} (ht : t ∈ S) : |Y₂ t| ≤ B := by
    unfold Y₂
    rw [abs_mul,abs_neg,hsAbs,one_mul]
    exact (Complex.abs_im_le_norm _).trans (D.accel _ ht)
  let X (y : ℝ) := X₀ (ι y)
  let X₁ (y : ℝ) := X₀₁ (ι y)/Y₁ (ι y)
  let X₂ (y : ℝ) := (X₀₂ (ι y)*Y₁ (ι y)-X₀₁ (ι y)*Y₂ (ι y))/(Y₁ (ι y))^3
  have hXdata (y : ℝ) (hy : y ∈ U) : HasDerivAt X (X₁ y) y ∧
      mx/V ≤ X₁ y ∧ X₁ y ≤ V/my := by
    have ht := hsub (hi y hy).1
    have H' := (hX _ ht).comp y (hι y hy).hasDerivAt
    have hE : HasDerivAt X (X₁ y) y := by
      simpa only [X,X₁,Function.comp_def,div_eq_mul_inv,mul_comm] using H'
    exact ⟨hE,div_le_div₀ (D.x_pos.le.trans (D.horizontal _ ht)) (D.horizontal _ ht)
      (hYpos ht) (hYupper ht),div_le_div₀ D.speed_pos.le ((le_abs_self _).trans (hXabs ht))
      D.y_pos (D.vertical _ ht)⟩
  refine ⟨{
    index := ι
    X := X
    X₁ := X₁
    X₂ := X₂
    index_zero := hi₀
    horizontal_zero := by simp [X,X₀,hi₀,D.anchor]
    index_mem := fun y hy => (hi y hy).1
    right := fun y hy => (hi y hy).2
    left := hleft
    indexDerivative := hι
    point := ?_
    first := fun y hy => ⟨(hXdata y hy).1,rfl,(hXdata y hy).2⟩
    second := ?_
    second_cont := ?_
    horizontal_strictMono := ?_
  }⟩
  · intro y hy
    have h := (hi y hy).2
    change σ*(A.im-(γ (ι y)).im) = y at h
    have hIm : (γ (ι y)).im = A.im-σ*y := by
      have hh := congrArg (fun x : ℝ => σ*x) h
      simpa only [← mul_assoc,hσ2,one_mul] using
        (show (γ (ι y)).im = A.im-σ*y by
          have HH : σ*σ*(A.im-(γ (ι y)).im) = σ*y := by simpa only [mul_assoc] using hh
          rw [hσ2,one_mul] at HH
          linarith)
    apply Complex.ext
    · simp [X,X₀,Complex.mul_re]
    · simpa [Complex.mul_im] using hIm
  · intro y hy
    let t := ι y
    have ht : t ∈ S := hsub (hi y hy).1
    have hYp := hYpos ht
    let zz := (X₀₂ t*Y₁ t-X₀₁ t*Y₂ t)/(Y₁ t)^3
    have H' := ((hX₁ t ht).div (hY₁ t ht) hYp.ne').comp y (hι y hy).hasDerivAt
    have hEq : (X₀₂ t*Y₁ t-X₀₁ t*Y₂ t)/(Y₁ t)^2*(Y₁ t)⁻¹ = zz := by
      unfold zz
      field_simp [hYp.ne']
    have Hz : HasDerivAt X₁ zz y := by
      have h := H'
      change HasDerivAt X₁ ((X₀₂ t*Y₁ t-X₀₁ t*Y₂ t)/(Y₁ t)^2*(Y₁ t)⁻¹) y at h
      rwa [hEq] at h
    have hb : |X₀₂ t*Y₁ t-X₀₁ t*Y₂ t| ≤ 2*V*B := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (X₀₂ t) (Y₁ t),abs_mul (X₀₁ t) (Y₂ t),abs_of_pos hYp]
      have h₁ := mul_le_mul (hX₂abs ht) (hYupper ht) hYp.le D.accel_nonneg
      have h₂ := mul_le_mul (hXabs ht) (hY₂abs ht) (abs_nonneg _) D.speed_pos.le
      linarith only [h₁,h₂]
    change HasDerivAt X₁ zz y ∧ |zz| ≤ _
    refine ⟨Hz,?_⟩
    rw [show |zz| = |X₀₂ t*Y₁ t-X₀₁ t*Y₂ t|/(Y₁ t)^3 by
      unfold zz
      rw [abs_div,abs_of_pos (pow_pos hYp _) ] ]
    exact div_le_div₀ (by have := D.speed_pos; have := D.accel_nonneg; positivity)
      hb (by have := D.y_pos; positivity) (pow_le_pow_left₀ D.y_pos.le (D.vertical t ht) 3)
  · intro y hy
    have ht := hsub (hi y hy).1
    have hu := (hι y hy).hasDerivAt.continuousAt
    have hw := (D.second_cont _ ht).comp hu
    have hxc : ContinuousAt (fun y => X₀₂ (ι y)) y := Complex.continuous_re.continuousAt.comp hw
    have hyc : ContinuousAt (fun y => Y₂ (ι y)) y := by
      exact ContinuousAt.mul continuousAt_const (Complex.continuous_im.continuousAt.comp hw)
    have hx₁c := (hX₁ _ ht).continuousAt.comp hu
    have hy₁c := (hY₁ _ ht).continuousAt.comp hu
    exact ((((hxc.mul hy₁c).sub (hx₁c.mul hyc)).div (hy₁c.pow 3)
      (pow_ne_zero _ (hYpos ht).ne')).continuousWithinAt)
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 H)
      (fun y hy => (hXdata y hy).1.continuousAt.continuousWithinAt)
    intro y hy
    have H' := hXdata y (interior_subset hy)
    rw [H'.1.deriv]
    exact (div_pos D.x_pos D.speed_pos).trans_le H'.2.1

/-- Bundle the quantitative graph with its exact negative chart value.
For physical chart parameters apply physicalEndpointInverseCertificate_inward_uniform
to supply the two center inequalities used here. -/
theorem physicalEndpointInverseCertificate_inward_graph
    {A : ℂ} {L : ℂ → ℂ} {r s dlo dhi K μ σ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    (hs : 0 < s) (hlo : 0 < dlo) (hhi : 0 < dhi) (hK : 0 ≤ K) (hμ : 0 < μ)
    (hσ : σ = 1 ∨ σ = -1)
    (hx : μ*dhi⁻¹ ≤ (-D.Z₁ 0).re)
    (hy : ‖D.Z₁ 0‖/2 ≤ (((starRingEnd ℂ) (-((σ:ℂ)*I)))*(-D.Z₁ 0)).re) :
    let T := physicalInwardRadius s dlo dhi K μ
    let B := physicalInwardAccel dlo K
    let V := ((8/9)*dlo)⁻¹
    ∃ G : PhysicalInwardGraphCertificate
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      A σ T (μ*dhi⁻¹/2) (dhi⁻¹/4) V B,
    ∀ y ∈ Icc 0 ((dhi⁻¹/4)*(T/2)),
      L (D.Z (-(G.index y:ℂ))-A) = -(G.index y:ℂ) := by
  intro T B V
  have H := physicalEndpointInverseCertificate_inward_ray D hs hlo hhi hK hμ hσ hx
    (by simpa only [neg_mul] using hy)
  obtain ⟨G⟩ := H.graph
  refine ⟨G, ?_⟩
  intro y hy
  have ht := G.index_mem y hy
  have hTS : T ≤ s/2 := min_le_left _ _
  have hw : -(G.index y:ℂ) ∈ closedBall (0:ℂ) s := by
    rw [mem_closedBall_iff_norm,sub_zero,norm_neg,Complex.norm_of_nonneg ht.1]
    linarith [ht.2]
  exact (D.right _ hw).2

end Nuttall.DeficitI
