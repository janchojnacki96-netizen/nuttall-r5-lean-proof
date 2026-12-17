import Nuttall.DeficitIIFirstModeMiddleRawBankThroughReal
import Nuttall.DeficitIIFirstModeNativeMiddleLabelCarriers
import Nuttall.DeficitIIFirstModeRealCapFromSelectedMiddleBand

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- On the exact central native parent, the offset chart supplies the
closed-interval guards of C174. On the real level the same margin
χ(0) − ρ works on either rail and for either bank. -/
theorem firstMode_native_central_raw_bank_memLp_of_carrier
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K l r ρ S : ℝ} {χ : ℝ → ℝ}
    {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) W)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hρ : 0 < ρ) (hS : ρ < S)
    (hCross : 0 < χ 0-ρ)
    (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (right : Bool) (child : Fin (G.R right (Sum.inr none)).cells.count)
    (hCarrier : (G.N right (.inr none)).closedSource =
      graphPoint (fun y => χ y+sideSign right*ρ) '' Icc (c64CentralLo G) (c64CentralHi G))
    (hLo : -b < c64CentralLo G) (hHi : c64CentralHi G < b) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr none),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    ContinuousOn A.point (Icc l r) →
    (∀ s∈Icc l r, A.point s ∈ A.closedSource) →
    ∀ tag : Option Bool,
      let bank := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c
        (upperVerticalGConstant a u h R lam ε) tag (A.point s)
      ContinuousOn bank (Icc l r) ∧ MemLp bank 2 (volume.restrict (Icc l r)) := by
  intro i A hA hMem tag bank
  have hc : 0 < χ 0 := by linarith only [hCross,hρ]
  have hGraph (s : ℝ) (hs : s∈Icc l r) :
      (A.point s).im ∈ Ioo (-b) b ∧
      (A.point s).re = χ (A.point s).im+sideSign right*ρ := by
    have hm := hMem s hs
    change A.point s ∈ ((G.R right (.inr none)).cells.source child).closedSource at hm
    have hp := (G.R right (.inr none)).cells.source_subset_parent child hm
    rw [hCarrier] at hp
    obtain ⟨y,hy,hw⟩ := hp
    rw [←hw]
    change (cartPoint (χ y+sideSign right*ρ) y).im ∈ Ioo (-b) b ∧
      (cartPoint (χ y+sideSign right*ρ) y).re =
        χ (cartPoint (χ y+sideSign right*ρ) y).im+sideSign right*ρ
    simpa only [cartPoint_re,cartPoint_im] using
      (show y∈Ioo (-b) b ∧ χ y+sideSign right*ρ = χ y+sideSign right*ρ from
        ⟨⟨hLo.trans_le hy.1,hy.2.trans_lt hHi⟩,rfl⟩)
  have hOffset : |sideSign right*ρ| = ρ := by
    cases right <;> simp [sideSign,abs_of_pos hρ]
  have hoff (s : ℝ) (hs : s∈Icc l r) : A.point s ∉ range (physicalMomentPoint a b χ) := by
    obtain ⟨hy,hre⟩ := hGraph s hs
    rintro ⟨y,hw⟩
    have he : y=(A.point s).im := by simpa only [physicalMomentPoint_im] using congrArg Complex.im hw
    subst y
    have he := congrArg Complex.re hw
    rw [physicalMomentPoint,if_pos hy,cartPoint_re] at he
    have hz : sideSign right*ρ = 0 := by linarith only [he,hre]
    rw [hz,abs_zero] at hOffset
    exact hρ.ne hOffset
  have hdom (s : ℝ) (hs : s∈Icc l r) : A.point s ∈ firstModeLogDomain d := by
    obtain ⟨hy,hre⟩ := hGraph s hs
    let w := A.point s
    let k := cartPoint (χ w.im) w.im
    have hk : k ∈ curvedCut b χ := by
      change k.im ∈ Icc (-b) b ∧ k.re=χ k.im
      simp only [k,cartPoint_re,cartPoint_im]
      exact ⟨Ioo_subset_Icc_self hy,True.intro⟩
    have hEq : w-k = ((w.re-χ w.im:ℝ):ℂ) := by
      apply Complex.ext <;> simp [k,Complex.sub_re,Complex.sub_im,cartPoint_im,cartPoint_re]
    have hDist := infDist_le_dist_of_mem (x:=w) hk
    have hDiff : w.re-χ w.im = sideSign right*ρ := by
      change (A.point s).re-χ (A.point s).im = sideSign right*ρ
      linarith only [hre]
    rw [dist_eq_norm,hEq,Complex.norm_real,Real.norm_eq_abs,hDiff,hOffset] at hDist
    exact HS.tube_subset (show w ∈ physicalCutTube (curvedCut b χ) S from hDist.trans_lt hS)
  have hpos (s : ℝ) (hs : s∈Icc l r) (hy : (A.point s).im = 0) : 0 < (A.point s).re := by
    have hre := (hGraph s hs).2
    rw [hy] at hre
    have hLow := (abs_le.mp hOffset.le).1
    linarith only [hLow,hre,hCross]
  exact firstMode_native_middle_raw_bank_memLp_through_real G HS hu hh hd hc haPhys hb₂
    hDegree c hI right none child tag hA hoff (fun s hs _ => hdom s hs)
    (fun s hs he _ => hpos s hs he)

end
end Nuttall.DeficitII
