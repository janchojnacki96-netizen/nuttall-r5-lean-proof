import Nuttall.DeficitIPhysicalPhaseAdapter

namespace Nuttall.DeficitI.EndpointLogDifference

open Complex Set Filter MeasureTheory Metric
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open scoped Interval Topology

noncomputable section

/-- Quantitative branch clearance on the
entire real segment 0 ≤ t ≤ 1. -/
theorem segment_re_lower
    {p : ℂ} {t : ℝ}
    (hp : p.re ≤ 1/2)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (1/2 : ℝ) ≤
      (1-(t:ℂ)*p).re := by
  have H := mul_le_mul_of_nonneg_left
    hp ht.1
  simp only [Complex.sub_re,
    Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  linarith [ht.2]

theorem segment_mem_slitPlane
    {p : ℂ} {t : ℝ}
    (hp : p.re ≤ 1/2)
    (ht : t ∈ Icc (0:ℝ) 1) :
    1-(t:ℂ)*p ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr
    (Or.inl ((by norm_num : (0:ℝ)<1/2).trans_le
      (segment_re_lower hp ht)))

/-- Exact denominator identity.
No identity involving logarithms is used. -/
theorem phaseDenom_product
    {u h : ℝ} {w p q : ℂ}
    (hsum :
      (u:ℂ)*(p+q) = (u:ℂ)-(h:ℂ)-w)
    (hprod :
      (u:ℂ)*(p*q) = -(h:ℂ))
    (t : ℝ) :
    (u:ℂ)*(1-(t:ℂ)*p)*(1-(t:ℂ)*q) =
      phaseDenom u h w t := by
  calc
    _ = (u:ℂ) -
        (t:ℂ)*((u:ℂ)*(p+q)) +
        (t:ℂ)^2*((u:ℂ)*(p*q)) := by ring
    _ = _ := by
      rw [hsum, hprod]
      unfold phaseDenom
      push_cast
      ring

/-- Differentiate one logarithm on its
own verified branch. -/
theorem segment_log_hasDerivAt
    {p : ℂ} {t : ℝ}
    (hp : p.re ≤ 1/2)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt
      (fun s : ℝ =>
        Complex.log (1-(s:ℂ)*p))
      ((1-(t:ℂ)*p)⁻¹*(-p)) t := by

  have hd : HasDerivAt
      (fun s : ℝ => 1-(s:ℂ)*p)
      (-p) t := by
    simpa only [
      Complex.ofReal_one, one_mul, id_eq]
      using
        (((hasDerivAt_id t).ofReal_comp).mul_const p).const_sub (1:ℂ)

  exact (Complex.hasDerivAt_log
    (segment_mem_slitPlane hp ht)).comp t hd

/-- The rational and logarithmic identities
needed by physical_phase_deriv_of_sheets. -/
theorem sheet_log_difference
    {u h : ℝ} {w p q T : ℂ}
    (hu : 0 < u)
    (hp : p.re ≤ 1/2)
    (hq : q.re ≤ 1/2)
    (hsum :
      (u:ℂ)*(p+q) = (u:ℂ)-(h:ℂ)-w)
    (hprod :
      (u:ℂ)*(p*q) = -(h:ℂ))
    (hT : (u:ℂ)*(p-q) = T) :
    p/(1-p)-q/(1-q) = T/w ∧
    Complex.log (1-p)-Complex.log (1-q) =
      -T*(∫ t in (0:ℝ)..1,
        (phaseDenom u h w t)⁻¹) := by

  have hu0 : (u:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hu.ne'

  have hp0 (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      1-(t:ℂ)*p ≠ 0 :=
    Complex.slitPlane_ne_zero
      (segment_mem_slitPlane hp ht)

  have hq0 (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      1-(t:ℂ)*q ≠ 0 :=
    Complex.slitPlane_ne_zero
      (segment_mem_slitPlane hq ht)

  have hD (t : ℝ) :=
    phaseDenom_product hsum hprod t

  have hD0 (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      phaseDenom u h w t ≠ 0 := by
    rw [← hD t]
    exact mul_ne_zero
      (mul_ne_zero hu0 (hp0 t ht))
      (hq0 t ht)

  have hc : ContinuousOn
      (phaseDenom u h w)
      (Icc (0:ℝ) 1) := by
    unfold phaseDenom
    fun_prop

  have hi : IntervalIntegrable
      (fun t => (phaseDenom u h w t)⁻¹)
      volume 0 1 :=
    (hc.inv₀ hD0).intervalIntegrable_of_Icc
      (by norm_num)

  constructor

  · have hp1 : 1-p ≠ 0 := by
      simpa using hp0 1 (by norm_num)

    have hq1 : 1-q ≠ 0 := by
      simpa using hq0 1 (by norm_num)

    have hw :
        (u:ℂ)*(1-p)*(1-q) = w := by
      simpa [phaseDenom] using hD 1

    rw [← hw, ← hT]
    field_simp [hu0, hp1, hq1] <;> ring

  · have hd : ∀ t ∈ uIcc (0:ℝ) 1,
        HasDerivAt
          (fun s : ℝ =>
            Complex.log (1-(s:ℂ)*p) -
              Complex.log (1-(s:ℂ)*q))
          (-T*(phaseDenom u h w t)⁻¹) t := by

      intro t ht
      rw [uIcc_of_le
        (by norm_num : (0:ℝ) ≤ 1)] at ht

      have H :=
        (segment_log_hasDerivAt hp ht).sub
          (segment_log_hasDerivAt hq ht)

      have he :
          (1-(t:ℂ)*p)⁻¹*(-p) -
            (1-(t:ℂ)*q)⁻¹*(-q) =
          -T*(phaseDenom u h w t)⁻¹ := by

        rw [← hD t, ← hT]
        field_simp
          [hu0, hp0 t ht, hq0 t ht] <;> ring

      rw [he] at H
      exact H

    have HFTC :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        hd (hi.const_mul (-T))

    rw [intervalIntegral.integral_const_mul]
      at HFTC

    simpa only [
      Complex.ofReal_zero, Complex.ofReal_one,
      zero_mul, one_mul, sub_zero,
      Complex.log_one, sub_self]
      using HFTC.symm

/-! Local verification for the actual lifted sheets. -/

private theorem liftedSheet_cont_zero
    (a u : ℝ) (A c B₀ s : ℂ) :
    ContinuousAt
      (liftedSheet a u A c B₀ s) 0 := by

  have hB : AnalyticAt ℂ
      (rootFactor c B₀) 0 := by
    rw [show rootFactor c B₀ = endpointH c B₀ (fun _ => 1) by funext v; simp [endpointH] ]
    exact
      (endpointH_analytic
        (c := c) (B₀ := B₀)
        (m := fun _ : ℂ => (1:ℂ))
        analyticAt_const)

  have hv : ContinuousAt
      (fun v : ℂ => v^2) 0 := by
    fun_prop

  have hB' : ContinuousAt
      (rootFactor c B₀) ((0:ℂ)^2) := by
    simpa using hB.continuousAt

  have hcomp : ContinuousAt
      (fun v : ℂ =>
        rootFactor c B₀ (v^2)) 0 :=
    hB'.comp (f := fun v : ℂ => v^2) hv

  unfold liftedSheet

  exact
    ((continuousAt_const.sub
      (continuousAt_const.add hv)).add
        ((continuousAt_const.mul
          continuousAt_id).mul hcomp)).div_const _

private theorem liftedSheet_re_zero
    {a u : ℝ} {A c B₀ s : ℂ}
    (hA : A.re = a) :
    (liftedSheet a u A c B₀ s 0).re = 0 := by

  have he :
      liftedSheet a u A c B₀ s 0 =
        ((a:ℂ)-A)/(2*(u:ℂ)) := by
    simp [liftedSheet]

  rw [he,
    show (2:ℂ)*(u:ℂ) =
      ((2*u:ℝ):ℂ) by simp,
    Complex.div_ofReal_re,
    Complex.sub_re, Complex.ofReal_re,
    hA, sub_self, zero_div]

/-- Local logarithmic identity for the actual
liftedSheet definitions.

All branch conditions and sheet products are
derived. Only the exact endpoint algebra is
supplied as input. -/
theorem lifted_log_difference_local
    {a u h : ℝ} {A c B₀ : ℂ}
    (hu : 0 < u)
    (ha : a = u-h)
    (hAre : A.re = a)
    (hA :
      (A-(a:ℂ))^2 =
        -(4*(u:ℂ)*(h:ℂ)))
    (hc : c = 2*(A-(a:ℂ)))
    (hc0 : c ≠ 0)
    (hB : B₀^2 = c) :
    ∃ r > 0, ∀ v ∈ ball (0:ℂ) r,
      let w := A+v^2
      let T := v*rootFactor c B₀ (v^2)
      let p := liftedSheet a u A c B₀ 1 v
      let q := liftedSheet a u A c B₀ (-1) v
      (∀ t ∈ Icc (0:ℝ) 1,
        1-(t:ℂ)*p ∈ Complex.slitPlane ∧
        1-(t:ℂ)*q ∈ Complex.slitPlane) ∧
      (∀ t : ℝ,
        (u:ℂ)*(1-(t:ℂ)*p)*(1-(t:ℂ)*q) =
          phaseDenom u h w t) ∧
      p/(1-p)-q/(1-q) = T/w ∧
      Complex.log (1-p)-Complex.log (1-q) =
        -T*(∫ t in (0:ℝ)..1,
          (phaseDenom u h w t)⁻¹) := by

  have hu0 : (u:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hu.ne'

  have hlocal (s : ℂ) :
      ∀ᶠ v in 𝓝 (0:ℂ),
        (liftedSheet a u A c B₀ s v).re <
          (1/2 : ℝ) := by

    have H : ContinuousAt
        (fun v =>
          (liftedSheet a u A c B₀ s v).re)
        0 :=
      Complex.continuous_re.continuousAt.comp
        (liftedSheet_cont_zero a u A c B₀ s)

    apply H.eventually_lt continuousAt_const

    rw [liftedSheet_re_zero hAre]
    norm_num

  have hnorm : ContinuousAt
      (fun v : ℂ => ‖1+v^2/c‖) 0 := by
    fun_prop

  have hroot :
      ∀ᶠ v in 𝓝 (0:ℂ),
        0 < ‖1+v^2/c‖ :=
    continuousAt_const.eventually_lt
      hnorm (by simp)

  have hloc :
      ∀ᶠ v in 𝓝 (0:ℂ),
        (liftedSheet a u A c B₀ 1 v).re <
          (1/2 : ℝ) ∧
        (liftedSheet a u A c B₀ (-1) v).re <
          (1/2 : ℝ) ∧
        0 < ‖1+v^2/c‖ := by

    filter_upwards [
      hlocal 1, hlocal (-1), hroot]
      with v hp hq hn

    exact ⟨hp, hq, hn⟩

  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp hloc

  refine ⟨r, hr, ?_⟩
  intro v hv w T p q

  obtain ⟨hp, hq, hn⟩ := hball v hv

  have hTsq :
      T^2 = ((a:ℂ)-w)^2 +
        4*(u:ℂ)*(h:ℂ) := by
    calc
      _ = v^2*(c+v^2) := by
        dsimp [T]
        rw [mul_pow,
          rootFactor_square hc0 hB
            (norm_pos_iff.mp hn)]
      _ = _ := by
        dsimp [w]
        rw [hc]
        linear_combination -hA

  have hpForm :
      p = ((a:ℂ)-w+T)/(2*(u:ℂ)) := by
    simp [p, w, T, liftedSheet]

  have hqForm :
      q = ((a:ℂ)-w-T)/(2*(u:ℂ)) := by
    simp [q, w, T, liftedSheet,
      sub_eq_add_neg, neg_mul]

  have hsum :
      (u:ℂ)*(p+q) = (u:ℂ)-(h:ℂ)-w := by
    rw [hpForm, hqForm, ha]
    push_cast
    field_simp [hu0] <;> ring

  have hprod :
      (u:ℂ)*(p*q) = -(h:ℂ) := by
    calc
      _ = (((a:ℂ)-w)^2-T^2)/
          (4*(u:ℂ)) := by
        rw [hpForm, hqForm]
        field_simp [hu0] <;> ring
      _ = _ := by
        rw [hTsq]
        field_simp [hu0] <;> ring

  have hT : (u:ℂ)*(p-q) = T := by
    rw [hpForm, hqForm]
    field_simp [hu0] <;> ring

  have H :=
    sheet_log_difference hu
      hp.le hq.le hsum hprod hT

  refine ⟨?_, ?_, H.1, H.2⟩

  · intro t ht
    exact ⟨
      segment_mem_slitPlane hp.le ht,
      segment_mem_slitPlane hq.le ht⟩

  · exact phaseDenom_product hsum hprod

#print axioms segment_re_lower
#print axioms segment_mem_slitPlane
#print axioms phaseDenom_product
#print axioms segment_log_hasDerivAt
#print axioms sheet_log_difference
#print axioms lifted_log_difference_local

end

end Nuttall.DeficitI.EndpointLogDifference

