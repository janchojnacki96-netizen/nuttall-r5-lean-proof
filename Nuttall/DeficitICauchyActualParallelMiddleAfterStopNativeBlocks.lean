import Nuttall.DeficitICauchyActualSeparatedRadialNativeBlocks
import Nuttall.DeficitICauchyActualEndpointMiddleIncidences

/-! On the true clipped parallel route, the signed physical height
does not pass its own actual stop. All middle cells starting a
definite inward distance beyond that stop are therefore separated
in both directions. Uses original height, never a straight model
extended past the actual stop. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

namespace Nuttall.DeficitI

/-- On the same fixed-width schedule, the center and the remote
    splice have at least ρ signed height after the actual clipped
    stop whenever ρ≤3w. The nearest splice is not in these sets. -/
theorem d8ActualFixedWindow_afterStop_gap {ρ w yL yU : ℝ} (hρw : ρ ≤ 3*w)
    (tip : Bool) {y : ℝ}
    (hy : y ∈ (if tip then Icc (yL+w) (-(yU+4*w))
      else Icc (yL+4*w) (-(yU+w)))) :
    (-sideSign tip)*(if tip then -(yU+w) else yL+w)+ρ ≤ (-sideSign tip)*y := by
  cases tip
  · change y ∈ Icc (yL+4*w) (-(yU+w)) at hy
    simp only [sideSign,Bool.false_eq_true,ite_false,neg_neg,one_mul]
    linarith only [hy.1,hρw]
  · change y ∈ Icc (yL+w) (-(yU+4*w)) at hy
    simp only [sideSign,ite_true,neg_one_mul]
    linarith only [hy.2,hρw]

set_option maxHeartbeats 800000 in
theorem d8ActualParallel_middleAfterStop_nativeCells_blocks
    {q : Scales} {O : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool}
    (D : Chart q O F F₁ F₂ Z Z₁ (sideSign tip))
    {ρ K stop y₀ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁)
    (bank : Bool) (hStop : stop ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (hSeam : (Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip bank) stop)).im = y₀)
    {G : ℝ → ℝ} {Y : Set ℝ}
    (hY : ∀ y ∈ Y, (-sideSign tip)*y₀+ρ ≤ (-sideSign tip)*y)
    {A B : CauchyAnalyticSource} {γ v μ w : ℝ → ℂ} {L M a a' κ κ' ℓ m : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ ℓ)
    (H : CauchyNativeParentArcCell B μ w M a' κ' m)
    (hA : A.closedSource ⊆ (Z ∘ lensHorizontal (q.c₁*ρ) (endpointLensUpper tip bank)) ''
      Icc (2*(q.C₁*ρ)) stop)
    (hB : B.closedSource ⊆ graphPoint G '' Y)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hK : 1 ≤ K) (hℓ : ℓ ≤ K*ρ) (hm : m ≤ ρ) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ K/(2*Real.pi) ∧ ‖U‖ ≤ K/(2*Real.pi) ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U := by
  let P := fun t => Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip bank) t)
  let η := -sideSign tip
  have hMono : StrictMonoOn (fun t => η*(P t).im) (Icc (2*(q.C₁*ρ)) q.upper) :=
    d8ActualParallel_inwardHeight_strictMono D hρ hSmall bank
  have hI (y : ℝ) : (graphPoint G y).im = y := by simp [graphPoint,Complex.mul_im]
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hm' : m ≤ K*ρ := hm.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hρ.1.le)
  have hGap : ∀ z ∈ A.closedSource, ∀ u ∈ B.closedSource, (1:ℝ)*ρ ≤ ‖z-u‖ := by
    intro z hz u hu
    obtain ⟨r,hr,hzP⟩ := hA hz
    obtain ⟨y,hy,huG⟩ := hB hu
    have hzP' : P r = z := hzP
    have hSeam' : (P stop).im = y₀ := hSeam
    have hr' : r ∈ Icc (2*(q.C₁*ρ)) q.upper := ⟨hr.1,hr.2.trans hStop.2⟩
    have hP : η*z.im ≤ η*y₀ := by
      simpa only [hzP',hSeam'] using hMono.monotoneOn hr' hStop hr.2
    have hH : η*y₀+ρ ≤ η*u.im := by
      have hy' := hY y hy
      change η*y₀+ρ ≤ η*y at hy'
      simpa only [← huG,hI] using hy'
    have hS : ρ ≤ η*(u-z).im := by
      rw [Complex.sub_im,mul_sub]
      linarith only [hP,hH]
    have hN : η*(u-z).im ≤ ‖z-u‖ := by
      rw [norm_sub_rev z u]
      have hη : η = 1 ∨ η = -1 := by cases tip <;> simp [η,sideSign]
      rcases hη with he|he
      · rw [he,one_mul]
        exact Complex.im_le_norm _
      · rw [he,neg_one_mul]
        exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    simpa only [one_mul] using hS.trans hN
  obtain ⟨T,U,hT,hU,hTR,hUR⟩ := J.separatedBlocks_scale H hσ hτ hρ.1 hK₀
    (by norm_num : (0:ℝ) < 1) hℓ hm' hGap
  exact ⟨T,U,by simpa only [mul_one] using hT,by simpa only [mul_one] using hU,hTR,hUR⟩

end Nuttall.DeficitI
