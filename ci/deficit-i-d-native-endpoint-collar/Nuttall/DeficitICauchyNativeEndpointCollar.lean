import Nuttall.DeficitICauchyLensEndpointBlock
import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! Native D endpoint charts and collar arcs from one already chosen
physical B inverse. Neither coordinates nor ray labels are changed. -/

noncomputable section

open Complex Set Metric

namespace Nuttall.DeficitI

/-- The D chart uses the same physical inverse, derivative, center and
closed chart radius as the B certificate. -/
def d8NativeEndpointChart
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (hS : 0 ≤ S) (hdhi : 0 < dhi) : CauchyLensEndpointChart where
  Z := D.Z
  W := D.Z₁
  tip := A
  linear := D.Z₁ 0
  R := S
  R_nonneg := hS
  linear_ne_zero := norm_pos_iff.mp ((inv_pos.mpr hdhi).trans_le D.centerSpeedLower)
  anchor := D.zero
  deriv := fun w hw => (D.first w hw).1
  close := D.relativeFirst

/-- Original radial interval from the true circle exit to the
prescribed stop, equipped with the genuine arclength data. The ambient
jets use the interior of the very same inverse disk. -/
def d8NativeEndpointCollar
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ start stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (hS : 0 < S) (hdhi : 0 < dhi) (j : Bool)
    (hStart : 0 < start) (hOrd : start ≤ stop) (hStop : stop < S)
    (hCircle : ‖D.Z (cauchyAiryLensDirection j*(start : ℂ))-A‖ = ρ) :
    CauchyLensEndpointCollar (d8NativeEndpointChart D hS.le hdhi) ρ := by
  let C := d8NativeEndpointChart D hS.le hdhi
  let d := cauchyAiryLensDirection j
  let p (t : ℝ) := d*(t : ℂ)
  let acc (t : ℝ) := D.Z₂ (p t)*d*d
  have hUnit : ‖d‖ = 1 := cauchyAiryLensDirection_unit j
  have hLeft : -S < start := (neg_lt_zero.mpr hS).trans hStart
  have hDisk (t : ℝ) (ht : t ∈ Ioo (-S) S) : p t ∈ closedBall (0 : ℂ) S := by
    rw [mem_closedBall,dist_zero_right]
    change ‖d*(t : ℂ)‖ ≤ S
    rw [norm_mul,hUnit,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨ht.1.le,ht.2.le⟩
  have hDP (t : ℝ) : HasDerivAt p d t := by
    have H : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    simpa only [p,mul_one] using H.const_mul d
  have hc : 0 < ‖D.Z₁ 0‖ := (inv_pos.mpr hdhi).trans_le D.centerSpeedLower
  have hLo : 0 < (7/8 : ℝ)*‖D.Z₁ 0‖ := mul_pos (by norm_num) hc
  have hV₀ (t : ℝ) (ht : t ∈ Ioo (-S) S) : (7/8 : ℝ)*‖D.Z₁ 0‖ ≤ ‖C.velocity j t‖ := by
    have H := D.relativeFirst _ (hDisk t ht)
    have Q := norm_sub_norm_le (D.Z₁ 0) (D.Z₁ (p t))
    rw [norm_sub_rev] at Q
    change (7/8 : ℝ)*‖D.Z₁ 0‖ ≤ ‖D.Z₁ (p t)*d‖
    rw [norm_mul,hUnit,mul_one]
    linarith only [H,Q]
  have hCap (t : ℝ) (ht : t ∈ Icc start stop) : t ∈ Ioo (-S) S :=
    ⟨hLeft.trans_le ht.1,ht.2.trans_lt hStop⟩
  refine {
    side := j
    start := start
    stop := stop
    lo := -S
    hi := S
    acceleration := acc
    accelBound := K/((8/9 : ℝ)*dlo)^3
    start_mem := ⟨hStart.le,hOrd.trans hStop.le⟩
    stop_mem := ⟨hStart.le.trans hOrd,hStop.le⟩
    start_pos := hStart
    circle_exit := hCircle
    regular := ?_ }
  change CauchyRegularCurveData (C.point j) (C.velocity j) acc (-S) start stop S
    ((7/8 : ℝ)*‖D.Z₁ 0‖) (K/((8/9 : ℝ)*dlo)^3) ((9/8 : ℝ)*‖D.Z₁ 0‖)
  refine ⟨hLeft,hOrd,hStop,?_,?_,
    (fun t ht => norm_pos_iff.mp (hLo.trans_le (hV₀ t ht))),hLo,
    (fun t ht => hV₀ t (hCap t ht)),?_,?_⟩
  · intro t ht
    have H := (D.first _ (hDisk t ht)).1.scomp t (hDP t)
    change HasDerivAt (fun x => D.Z (p x)) (D.Z₁ (p t)*d) t
    simpa only [Function.comp_def,smul_eq_mul,mul_comm] using H
  · intro t ht
    have H := (D.second _ (hDisk t ht)).1.scomp t (hDP t)
    have H₁ : HasDerivAt (fun x => D.Z₁ (p x)) (D.Z₂ (p t)*d) t := by
      simpa only [Function.comp_def,smul_eq_mul,mul_comm] using H
    change HasDerivAt (fun x => D.Z₁ (p x)*d) (D.Z₂ (p t)*d*d) t
    exact H₁.mul_const d
  · intro t ht
    have H := D.relativeFirst _ (hDisk t (hCap t ht))
    have Q := norm_sub_norm_le (D.Z₁ (p t)) (D.Z₁ 0)
    change ‖D.Z₁ (p t)*d‖ ≤ (9/8 : ℝ)*‖D.Z₁ 0‖
    rw [norm_mul,hUnit,mul_one]
    linarith only [H,Q]
  · intro t ht
    simpa only [acc,norm_mul,hUnit,mul_one] using D.secondBound _ (hDisk t (hCap t ht))

/-- Quantitative constant used by the later small-radius shortness
test. It is a bound on the actual native arclength, not the model
radial width itself. -/
theorem CauchyLensEndpointCollar.length_le_native_speed
    {C : CauchyLensEndpointChart} {ρ : ℝ} (A : CauchyLensEndpointCollar C ρ) :
    A.len ≤ ((9/8 : ℝ)*‖C.linear‖)*(A.stop-A.start) :=
  A.regular.length_bounds.2

end Nuttall.DeficitI
