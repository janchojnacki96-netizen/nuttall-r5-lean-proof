import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts
import Nuttall.DeficitICauchyActualSeparatedRadialNativeBlocks
import Nuttall.DeficitICauchyActualReferenceTameFromChart
import Nuttall.DeficitICauchyActualConjugateUpperTame

/-! Opposite native middle graphs on the same actual height interval.
A real same-height lateral gap implies the required two-parameter
distance after the original graph Lipschitz cost. This is only an
individual short-cell norm bound, not an assertion that the entire
opposite bank operator is uniformly bounded. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensGlobalBlend

noncomputable section

namespace Nuttall.DeficitI

theorem CauchyNativeParentArcCell.closedSource_eq_chartImage
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L a κ ℓ : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ ℓ) :
    A.closedSource = (fun t => γ (a+t)) '' Icc 0 ℓ := by
  unfold CauchyAnalyticSource.closedSource
  rw [Set.image_congr J.point,J.support]
  exact (isCompact_Icc.image_of_continuousOn J.shortData.toFiniteArcData.continuousOn).isClosed.closure_eq

set_option maxHeartbeats 800000 in
theorem d8ActualOppositeMiddle_sameHeight_nativeCells_blocks
    {A B : CauchyAnalyticSource} {γ v μ w : ℝ → ℂ} {g h : ℝ → ℝ}
    {L M a b κ κ' ℓ m ρ lo hi V U c : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ ℓ)
    (K : CauchyNativeParentArcCell B μ w M b κ' m)
    (HJ : CauchyPhysicalGraphHeightBudget γ g L lo hi V)
    (HK : CauchyPhysicalGraphHeightBudget μ h M lo hi U)
    (hρ : 0 < ρ) (hc : 0 < c) (hℓ : ℓ ≤ ρ) (hm : m ≤ ρ)
    (hLateral : ∀ y ∈ Icc lo hi, c*ρ ≤ ‖graphPoint g y-graphPoint h y‖)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let C := c/(U+1)
    ∃ T S : CauchyArcOp, ‖T‖ ≤ 1/(2*Real.pi*C) ∧ ‖S‖ ≤ 1/(2*Real.pi*C) ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ S := by
  intro C
  have hU : 0 < U+1 := add_pos HK.speed_pos zero_lt_one
  have hC : 0 < C := div_pos hc hU
  have hGap : ∀ z ∈ A.closedSource, ∀ w ∈ B.closedSource, C*ρ ≤ ‖z-w‖ := by
    intro z hz u hu
    rw [J.closedSource_eq_chartImage] at hz
    rw [K.closedSource_eq_chartImage] at hu
    obtain ⟨s,hs,rfl⟩ := hz
    obtain ⟨t,ht,rfl⟩ := hu
    have hs' := J.parentParameter_mem s (J.support.symm ▸ hs)
    have ht' := K.parentParameter_mem t (K.support.symm ▸ ht)
    let y := (γ (a+s)).im
    let x := (μ (b+t)).im
    have hy : y ∈ Icc lo hi := HJ.band _ hs'
    have hx : x ∈ Icc lo hi := HK.band _ ht'
    have hgy : γ (a+s) = graphPoint g y := HJ.onGraph _ hs'
    have hhx : μ (b+t) = graphPoint h x := HK.onGraph _ ht'
    have hIm : |x-y| ≤ ‖γ (a+s)-μ (b+t)‖ := by
      rw [abs_sub_comm x y]
      simpa only [Complex.sub_im,y,x] using Complex.abs_im_le_norm (γ (a+s)-μ (b+t))
    have H := calc
      c*ρ ≤ ‖graphPoint g y-graphPoint h y‖ := hLateral _ hy
      _ ≤ ‖γ (a+s)-μ (b+t)‖+‖graphPoint h x-graphPoint h y‖ := by
        rw [← hgy,← hhx]
        have hAdd :
            γ (a+s)-graphPoint h y =
              (γ (a+s)-μ (b+t))+(μ (b+t)-graphPoint h y) := by ring
        rw [hAdd]
        exact norm_add_le _ _
      _ ≤ ‖γ (a+s)-μ (b+t)‖+U*|x-y| :=
        add_le_add le_rfl (HK.originalChord x hx y hy)
      _ ≤ (U+1)*‖γ (a+s)-μ (b+t)‖ := by
        calc
          _ ≤ ‖γ (a+s)-μ (b+t)‖+U*‖γ (a+s)-μ (b+t)‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hIm HK.speed_pos.le)
          _ = _ := by ring
    have he : C*ρ = (c*ρ)/(U+1) := by dsimp only [C]; ring
    rw [he]
    exact (div_le_iff₀ hU).2 (by simpa only [mul_comm] using H)
  exact J.separatedBlocks_scale K hσ hτ hρ (by norm_num) hC
    (by simpa only [one_mul] using hℓ) (by simpa only [one_mul] using hm) hGap

theorem d8ActualCentralTranslate_sameHeight_gap (χ : ℝ → ℝ) {ρ y : ℝ} (hρ : 0 ≤ ρ) :
    2*ρ ≤ ‖graphPoint (fun x => χ x+ρ) y-graphPoint (fun x => χ x-ρ) y‖ := by
  have h := Complex.abs_re_le_norm
    (graphPoint (fun x => χ x+ρ) y-graphPoint (fun x => χ x-ρ) y)
  have he : ((graphPoint (fun x => χ x+ρ) y-graphPoint (fun x => χ x-ρ) y).re) = 2*ρ := by
    simp only [graphPoint,Complex.sub_re,Complex.add_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    ring
  rw [he,abs_of_nonneg (mul_nonneg (by norm_num) hρ)] at h
  exact h

/- Actual paired fixed-width splice geometry, at its original
ordinate on both tips. No additional slope or separation premise
is needed beyond the actual chart inputs. -/
set_option maxHeartbeats 1000000 in
theorem d8ActualSplices_sameHeight_lateralGap
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1) (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    {χ : ℝ → ℝ}
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (W (-(t : ℂ))).im = W (-(t : ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R) :
    let w := d8AxisFixedWidth q
    let yL := (W (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := fun bank => d8ActualOldHorizontalBank q W false bank ρ
    let xU := fun bank u => d8ActualOldHorizontalBank q Z true bank ρ (-u)
    let gL := fun bank => joinedPhysical lL rL aL w ρ bank χ (xL bank)
    let gU := fun bank y => joinedPhysical lU rU aU w ρ bank (fun u => χ (-u)) (xU bank) (-y)
    let C := 2*min (q.c₁/q.M) 1
    0 < C ∧
    (∀ y ∈ Icc lL rL, C*ρ ≤ ‖graphPoint (gL true) y-graphPoint (gL false) y‖) ∧
    (∀ y ∈ Icc (-rU) (-lU), C*ρ ≤ ‖graphPoint (gU true) y-graphPoint (gU false) y‖) := by
  intro w yL yU lL aL rL lU aU rU xL xU gL gU C
  have HL := d8ActualJoinedReference_tamePair_of_chart DL hχL hρ hR
  have HU := d8ActualUpperReference_tamePair_of_chart DU hχU hρ hR
  have hC : 0 < C := mul_pos (by norm_num) HL.2.2.2.1
  have hPhysical (P N : ℝ → ℝ) (y : ℝ) (hy : C*ρ ≤ P y-N y) :
      C*ρ ≤ ‖graphPoint P y-graphPoint N y‖ := by
    have hRe : (graphPoint P y-graphPoint N y).re = P y-N y := by
      simp [graphPoint,Complex.mul_re]
    exact hy.trans (by
      rw [← hRe]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _))
  refine ⟨hC,?_,?_⟩
  · intro y hy
    exact hPhysical (gL true) (gL false) y (HL.2.2.2.2 y hy).1
  · intro y hy
    have hy' : -y ∈ Icc lU rU := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    exact hPhysical (gU true) (gU false) y (HU.2.2.2.2 (-y) hy').1


end Nuttall.DeficitI
