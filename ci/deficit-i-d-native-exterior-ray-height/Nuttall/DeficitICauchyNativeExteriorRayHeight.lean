import Nuttall.DeficitICauchyNativeExteriorRaySequence

/-! The two exact signed normal paths preserve physical height.
This rules out both endpoint disks and every subset of the
original cut's height strip, without enclosing the turned lips. -/

noncomputable section
open Complex Set MeasureTheory

namespace Nuttall.DeficitI

theorem d8NativeExteriorRay_normal_abs_im
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    {a b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a (if i then b else -b))
    (hOut : ∀ i, (E i).o = if i then I else -I)
    (hRadius : ∀ i, (E i).ρ = ρ) (i j : Bool) (s h : ℝ) (hs : 0 < s) :
    let k := d8NativeExteriorRayIndex E M R i
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) k
    let e := d8StoppedContourOrientation circle kind k.1
    |(A.point s+((((e*physicalMellinBankSign j)*h:ℝ):ℂ)*I)*A.tangent s).im| =
      b+(s+ρ) := by
  intro k A e
  have hCoord : A.point s+((((e*physicalMellinBankSign j)*h:ℝ):ℂ)*I)*A.tangent s =
      physicalMellinTailPoint a b (physicalMellinBankSign i) (-physicalMellinBankSign j*h) (s+ρ) :=
    d8NativeExteriorRay_signed_normal_eq E M R circle kind hTip hOut hRadius i j s h hs
  rw [hCoord]
  exact physicalMellinTailPoint_abs_im hb (add_nonneg hs.le hρ)
    (by cases i <;> simp [physicalMellinBankSign])

theorem d8NativeExteriorRay_aboveHeight_outside_disks_and_strip
    (E : Bool → CauchyLensEndpointAssemblyData) {a b ρ : ℝ} (hb : 0 ≤ b)
    (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a (if i then b else -b))
    (hRadius : ∀ i, (E i).ρ = ρ) {z : ℂ} (hz : b+ρ < |z.im|)
    {K : Set ℂ} (hK : ∀ w ∈ K, |w.im| ≤ b) :
    z ∉ (⋃ i, Metric.closedBall (E i).chart.tip (E i).ρ) ∧ z ∉ K := by
  constructor
  · intro hDisk
    obtain ⟨l,hl⟩ := mem_iUnion.mp hDisk
    have hN : ‖z-(E l).chart.tip‖ ≤ ρ := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,hRadius l] using hl
    have hI := (Complex.abs_im_le_norm (z-(E l).chart.tip)).trans hN
    rw [Complex.sub_im] at hI
    have hA : |(E l).chart.tip.im| = b := by
      rw [hTip l]
      cases l <;> simp [cauchyD8CircleCenter,abs_of_nonneg hb]
    have hBed := abs_le.mp hI
    have hTipBed := abs_le.mp (le_of_eq hA)
    have hGe : |z.im| ≤ b+ρ :=
      abs_le.mpr ⟨by linarith only [hBed.1,hTipBed.1],by linarith only [hBed.2,hTipBed.2]⟩
    exact (not_lt_of_ge hGe) hz
  · intro hm
    have hρ : 0 ≤ ρ := (hRadius true) ▸ (E true).ρ_pos.le
    linarith only [hz,hK z hm,hρ]

end Nuttall.DeficitI
