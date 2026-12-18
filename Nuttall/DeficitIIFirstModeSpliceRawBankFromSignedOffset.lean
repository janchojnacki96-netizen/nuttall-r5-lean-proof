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

/-- A fixed splice bank inherits C174 from a signed nonzero offset
and the actual physical logarithm tube. A splice with no real height
needs no real-level positivity premise. -/
theorem firstMode_native_splice_raw_bank_memLp_of_signed_offset
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K l r δ M S lo hi : ℝ} {χ g : ℝ → ℝ}
    {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) W)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hδ : 0 < δ) (hS : M < S)
    (hCross : 0 < χ 0)
    (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (right tip : Bool) (child : Fin (G.R right (Sum.inr (some tip))).cells.count)
    (hCarrier : (G.N right (.inr (some tip))).closedSource = graphPoint g '' Icc lo hi)
    (hLo : -b < lo) (hHi : hi < b)
    (hSigned : ∀ y∈Icc lo hi, δ ≤ sideSign right*(g y-χ y) ∧ sideSign right*(g y-χ y) ≤ M)
    (hReal : 0 ∈ Icc lo hi → 0 < g 0) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr (some tip)),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    ContinuousOn A.point (Icc l r) →
    (∀ s∈Icc l r, A.point s ∈ A.closedSource) →
    ∀ tag : Option Bool,
      let bank := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c
        (upperVerticalGConstant a u h R lam ε) tag (A.point s)
      ContinuousOn bank (Icc l r) ∧ MemLp bank 2 (volume.restrict (Icc l r)) := by
  intro i A hA hMem tag bank
  have hGraph (s : ℝ) (hs : s∈Icc l r) :
      (A.point s).im ∈ Icc lo hi ∧ (A.point s).re = g (A.point s).im := by
    have hm := hMem s hs
    change A.point s ∈ ((G.R right (.inr (some tip))).cells.source child).closedSource at hm
    have hp := (G.R right (.inr (some tip))).cells.source_subset_parent child hm
    rw [hCarrier] at hp
    obtain ⟨y,hy,hw⟩ := hp
    rw [←hw]
    have him : (graphPoint g y).im = y := by
      simp [graphPoint,cartPoint]
    have hre : (graphPoint g y).re = g y := by
      simp [graphPoint,cartPoint]
    rw [him,hre]
    exact ⟨hy,rfl⟩
  have hHeight (s : ℝ) (hs : s∈Icc l r) : (A.point s).im ∈ Ioo (-b) b :=
    ⟨hLo.trans_le (hGraph s hs).1.1,(hGraph s hs).1.2.trans_lt hHi⟩
  have hOffset (s : ℝ) (hs : s∈Icc l r) :
      δ ≤ |(A.point s).re-χ (A.point s).im| ∧ |(A.point s).re-χ (A.point s).im| ≤ M := by
    obtain ⟨hy,hr⟩ := hGraph s hs
    rw [hr]
    obtain ⟨h₁,h₂⟩ := hSigned (A.point s).im hy
    cases right
    · simp [sideSign] at h₁ h₂
      rw [abs_of_neg (by linarith only [hδ,h₁])]
      exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
    · simp [sideSign] at h₁ h₂
      rw [abs_of_pos (hδ.trans_le h₁)]
      exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have hoff (s : ℝ) (hs : s∈Icc l r) : A.point s ∉ range (physicalMomentPoint a b χ) := by
    have hy := hHeight s hs
    rintro ⟨y,hw⟩
    have he : y=(A.point s).im := by simpa only [physicalMomentPoint_im] using congrArg Complex.im hw
    subst y
    have he := congrArg Complex.re hw
    rw [physicalMomentPoint,if_pos hy,cartPoint_re] at he
    have h := (hOffset s hs).1
    rw [←he,sub_self,abs_zero] at h
    exact (not_le_of_gt hδ) h
  have hdom (s : ℝ) (hs : s∈Icc l r) : A.point s ∈ firstModeLogDomain d := by
    have hy := hHeight s hs
    let w := A.point s
    let k := cartPoint (χ w.im) w.im
    have hk : k ∈ curvedCut b χ := by
      change k.im ∈ Icc (-b) b ∧ k.re=χ k.im
      simp only [k,cartPoint_re,cartPoint_im]
      exact ⟨Ioo_subset_Icc_self hy,True.intro⟩
    have hEq : w-k = ((w.re-χ w.im:ℝ):ℂ) := by
      apply Complex.ext <;> simp [k,Complex.sub_re,Complex.sub_im,cartPoint_im,cartPoint_re]
    have hDist := infDist_le_dist_of_mem (x:=w) hk
    rw [dist_eq_norm,hEq,Complex.norm_real,Real.norm_eq_abs] at hDist
    have hBound : infDist w (curvedCut b χ) ≤ M := hDist.trans (hOffset s hs).2
    exact HS.tube_subset (show w ∈ physicalCutTube (curvedCut b χ) S from hBound.trans_lt hS)
  have hpos (s : ℝ) (hs : s∈Icc l r) (hy : (A.point s).im = 0) : 0 < (A.point s).re := by
    obtain ⟨hHeight',hre⟩ := hGraph s hs
    rw [hy] at hHeight' hre
    rw [hre]
    exact hReal hHeight'
  exact firstMode_native_middle_raw_bank_memLp_through_real G HS hu hh hd hCross haPhys hb₂
    hDegree c hI right (some tip) child tag hA hoff (fun s hs _ => hdom s hs)
    (fun s hs he _ => hpos s hs he)

end
end Nuttall.DeficitII
