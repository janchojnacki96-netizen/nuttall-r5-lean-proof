import Nuttall.DeficitICauchyEndpointAngularProfile
import Nuttall.DeficitILensGlobalBlend

/-! The endpoint and joined graph classifiers agree on one literal
shared horizontal strip, off the two lip offsets and the cut.
Strict comparisons are furnished by the checked transverse
increment. A common strip and literal rail matching are hypotheses,
not consequences of the ordinary parallel traces. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensGlobalBlend

set_option autoImplicit false

/-- The same signed model height is order-reflecting on the checked
strip. The positive coefficient gives a quantitative sign witness
for any nonzero physical offset from an actual rail. -/
theorem horizontalStrip_signedHeight_margin
    {l L : ℂ→ℂ} {χ : ℝ→ℝ} {Y : Set ℝ} {σ η m M y a e : ℝ}
    (B : HorizontalStrip l L χ Y σ η m M) (hy : y∈Y)
    (ha : a∈Icc (-η) η) (he : e∈Icc (-η) η) :
    let F := signedHeight l χ σ y
    m*|e-a| ≤ |F e-F a| ∧
      (F e<F a ↔ e<a) ∧ (F a<F e ↔ a<e) := by
  intro F
  have hMono : StrictMonoOn F (Icc (-η) η) := by
    intro x hx z hz hxz
    have H := (horizontalStrip_increment B hy hx hz hxz.le).1
    exact sub_pos.mp ((mul_pos B.hm (sub_pos.mpr hxz)).trans_le H)
  have hCompare {x z : ℝ} (hx : x∈Icc (-η) η) (hz : z∈Icc (-η) η) :
      F x<F z ↔ x<z := by
    constructor
    · intro h
      by_contra! h'
      exact (not_le_of_gt h) (hMono.monotoneOn hz hx h')
    · exact hMono hx hz
  refine ⟨?_,hCompare he ha,hCompare ha he⟩
  rcases le_total a e with h | h
  · have hF := hMono.monotoneOn ha he h
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr hF)]
    exact (horizontalStrip_increment B hy ha he h).1
  · have hF := hMono.monotoneOn he ha h
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr hF),neg_sub,neg_sub]
    exact (horizontalStrip_increment B hy he ha h).1

/-- Orient the model test by the same sign as the physical left to
right strip coordinate. Both lip tests remain strict. -/
theorem endpointHorizontalStripRegion_eq_signed_height
    (tipUpper : Bool) (μ : ℝ) (z : ℂ) :
    let f := (-sideSign tipUpper)*z.im
    endpointHorizontalStripRegion tipUpper μ z =
      if -μ<f ∧ f<0 then some true
      else if 0<f ∧ f<μ then some false
      else none := by
  dsimp only
  cases tipUpper
  · by_cases hp : 0<z.im
    · simp [endpointHorizontalStripRegion,sideSign,hp,not_lt_of_ge hp.le]
    · simp [endpointHorizontalStripRegion,sideSign,hp]
  · have hup : (-μ < -z.im ∧ -z.im < 0) ↔ (0 < z.im ∧ z.im < μ) := by
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
    have hlow : (0 < -z.im ∧ -z.im < μ) ↔ (-μ < z.im ∧ z.im < 0) := by
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
    have hs : -sideSign true = -1 := by norm_num [sideSign]
    simp only [endpointHorizontalStripRegion,hs,neg_one_mul,hup,hlow,Bool.not_true]

/-- At a height where both joined graph rails really are the
actual model level sets, compare the two literal selectors.
The three excluded points are necessary for this strict form. -/
theorem d8JoinedPhysical_endpointHorizontal_labels_of_strip
    {l L : ℂ→ℂ} {χ xLeft xRight : ℝ→ℝ} {Y : Set ℝ}
    {η m M y a e b μ lo hi mid width ρ : ℝ} (tipUpper : Bool)
    (B : HorizontalStrip l L χ Y (-sideSign tipUpper) η m M) (hy : y∈Y)
    (ha : a∈Icc (-η) η) (he : e∈Icc (-η) η) (hb : b∈Icc (-η) η)
    (hμ : 0<μ) (heA : e≠a) (he0 : e≠0) (heB : e≠b)
    (hLeft : joinedPhysical lo hi mid width ρ false χ xLeft y=χ y+a)
    (hRight : joinedPhysical lo hi mid width ρ true χ xRight y=χ y+b)
    (hA : signedHeight l χ (-sideSign tipUpper) y a= -μ)
    (hB : signedHeight l χ (-sideSign tipUpper) y b=μ) :
    let w := shiftedPoint χ y e
    let F := signedHeight l χ (-sideSign tipUpper) y
    m*|e-a| ≤ |F e+μ| ∧ m*|e-b| ≤ |F e-μ| ∧ (l w).im ≠ 0 ∧
      endpointHorizontalStripRegion tipUpper μ (l w) =
        openedGraphLipRegion (joinedPhysical lo hi mid width ρ false χ xLeft)
          (joinedPhysical lo hi mid width ρ true χ xRight) χ w := by
  intro w F
  have hzero : (0:ℝ)∈Icc (-η) η := ⟨neg_nonpos.mpr B.hη.le,B.hη.le⟩
  have hF0 : F 0=0 := by simp [F,signedHeight,B.zero_height y hy]
  obtain ⟨hMa,hFa,haF⟩ := horizontalStrip_signedHeight_margin B hy ha he
  obtain ⟨hMb,hFb,hbF⟩ := horizontalStrip_signedHeight_margin B hy hb he
  obtain ⟨_,hFz,hzF⟩ := horizontalStrip_signedHeight_margin B hy hzero he
  change m*|e-a| ≤ |F e-F a| at hMa
  change m*|e-b| ≤ |F e-F b| at hMb
  change F e<F a ↔ e<a at hFa
  change F a<F e ↔ a<e at haF
  change F e<F b ↔ e<b at hFb
  change F b<F e ↔ b<e at hbF
  change F e<F 0 ↔ e<0 at hFz
  change F 0<F e ↔ 0<e at hzF
  have hA' : F a= -μ := hA
  have hB' : F b=μ := hB
  rw [hA'] at hFa haF
  rw [hB'] at hFb hbF
  rw [hF0] at hFz hzF
  have hIm : (l w).im ≠ 0 := by
    intro h
    have heF : F e=0 := by
      change (-sideSign tipUpper)*(l w).im=0
      rw [h,mul_zero]
    rcases lt_or_gt_of_ne he0 with H|H
    · exact (hFz.mpr H).ne heF
    · exact (hzF.mpr H).ne' heF
  have hwR : w.re=χ y+e := by simp [w,shiftedPoint,graphPoint,Complex.mul_re]
  have hwI : w.im=y := by simp [w,shiftedPoint,graphPoint,Complex.mul_im]
  have hlCmp : w.re<joinedPhysical lo hi mid width ρ false χ xLeft w.im ↔ e<a := by
    rw [hwR,hwI,hLeft]
    exact add_lt_add_iff_left _
  have hrCmp : joinedPhysical lo hi mid width ρ true χ xRight w.im<w.re ↔ b<e := by
    rw [hwR,hwI,hRight]
    exact add_lt_add_iff_left _
  have hcCmp : w.re<χ w.im ↔ e<0 := by
    rw [hwR,hwI]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨?_,?_,hIm,?_⟩
  · simpa only [sub_eq_add_neg,neg_neg,hA'] using hMa
  · simpa only [hB'] using hMb
  rw [endpointHorizontalStripRegion_eq_signed_height,openedGraphLipRegion]
  simp only [hlCmp,hrCmp,hcCmp]
  change (if -μ < F e ∧ F e<0 then some true else if 0<F e ∧ F e<μ then some false else none) =
    (if e<a ∨ b<e then none else if e<0 then some true else some false)
  simp only [haF,hFz,hzF,hFb]
  by_cases hOut : e<a ∨ b<e
  · rcases hOut with hl|hr
    · have hNa : ¬ a<e := not_lt_of_ge hl.le
      have hNz : ¬ 0<e := by
        have h₁ := hFa.mpr hl
        intro hp
        have h₂ := hzF.mpr hp
        linarith only [h₁,h₂,hμ]
      simp [hl,hNa,hNz]
    · have hNb : ¬ e<b := not_lt_of_ge hr.le
      have hNz : ¬ e<0 := by
        have h₁ := hbF.mpr hr
        intro hp
        have h₂ := hFz.mpr hp
        linarith only [h₁,h₂,hμ]
      simp [hr,hNb,hNz]
  · have hAE : a<e := lt_of_le_of_ne (not_lt.mp fun h=>hOut (Or.inl h)) heA.symm
    have hEB : e<b := lt_of_le_of_ne (not_lt.mp fun h=>hOut (Or.inr h)) heB
    by_cases hNeg : e<0
    · simp [hOut,hAE,hNeg]
    · have hPos : 0<e := lt_of_le_of_ne (not_lt.mp hNeg) he0.symm
      simp [hOut,hNeg,hPos,hEB]

/-- Put the sign comparison into the literal local H row on the
same chart, coefficient vector, and level. It requires actual
common strip membership and rail offsets at this tested height. -/
theorem d8JoinedPhysical_endpointProfile_rawH_of_strip
    (q p : ℕ) (a₀ b₀ u h R lam d ε : ℝ) (c : Fin p→ℂ) (ell A : ℂ)
    {chart L : ℂ→ℂ} {χ xLeft xRight : ℝ→ℝ} {Y : Set ℝ}
    {η m M y a e b lo hi mid width ρ c₁ C₁ : ℝ} (tipUpper : Bool)
    (B : HorizontalStrip (fun z => chart (z-A)) L χ Y (-sideSign tipUpper) η m M)
    (hy : y∈Y) (ha : a∈Icc (-η) η) (he : e∈Icc (-η) η) (hb : b∈Icc (-η) η)
    (hρ : 0<ρ) (hc : 0<c₁) (hSmall : 2*c₁≤C₁)
    (heA : e≠a) (he0 : e≠0) (heB : e≠b)
    (hLeft : joinedPhysical lo hi mid width ρ false χ xLeft y=χ y+a)
    (hRight : joinedPhysical lo hi mid width ρ true χ xRight y=χ y+b)
    (hA : signedHeight (fun z => chart (z-A)) χ (-sideSign tipUpper) y a= -(c₁*ρ))
    (hB : signedHeight (fun z => chart (z-A)) χ (-sideSign tipUpper) y b=c₁*ρ) :
    let w := shiftedPoint χ y e
    let z := chart (w-A)
    let raw := d8ActualMellinLipRawRow q p a₀ b₀ u h R lam d ε χ c ell
    2*(C₁*ρ) ≤ ‖z‖ → z.re<0 →
    raw (endpointTwoLipAngularRegion tipUpper (lensTurnAngleAtSq ρ c₁ C₁) z) w =
      raw (openedGraphLipRegion (joinedPhysical lo hi mid width ρ false χ xLeft)
        (joinedPhysical lo hi mid width ρ true χ xRight) χ w) w := by
  intro w z raw hRad hRe
  obtain ⟨_,_,hIm,hLabel⟩ := d8JoinedPhysical_endpointHorizontal_labels_of_strip tipUpper
    B hy ha he hb (mul_pos hc hρ) heA he0 heB hLeft hRight hA hB
  have hModel := endpointTwoLipAngularRegion_profile_horizontal hρ hc hSmall tipUpper hRad hRe hIm
  exact congrArg (fun region => raw region w) (hModel.trans hLabel)

end Nuttall.DeficitI
