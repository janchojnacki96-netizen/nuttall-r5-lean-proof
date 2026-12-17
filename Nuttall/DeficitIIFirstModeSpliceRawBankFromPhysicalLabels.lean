import Nuttall.DeficitIIFirstModeSpliceRawBankWholeSupport
import Nuttall.DeficitIIFirstModeSplicePhysicalOffsetBounds
import Nuttall.DeficitIIFirstModeMiddleStrictTipHeights

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open LensPhysicalOrientation LensHorizontalOverlap LensEndpointAngles LensGlobalBlend
open scoped Topology Matrix ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Both actual labelled fixed-window splices satisfy the same native
whole-support bank estimate, from their literal oriented geometry.
The tube-width comparison and exclusion of real-height splices are
explicit physical inputs. -/
theorem firstMode_native_fixed_splice_raw_bank_memLp_of_labels
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K ρ S : ℝ} {χ : ℝ → ℝ} {V : Set ℂ}
    {FU FU₁ FU₂ ZU₁ FL FL₁ FL₂ ZL₁ : ℂ → ℂ}
    (DU : Chart G.Q (G.E true).chart.tip FU FU₁ FU₂ (G.E true).chart.Z ZU₁ 1)
    (DL : Chart G.Q (G.E false).chart.tip FL FL₁ FL₂ (G.E false).chart.Z ZL₁ (-1))
    (hχL : ∀ t ∈ Icc G.Q.t₀ G.Q.t₁,
      graphPoint χ ((G.E false).chart.Z (-(t : ℂ))).im = (G.E false).chart.Z (-(t : ℂ)))
    (hχU : ∀ t ∈ Icc G.Q.t₀ G.Q.t₁,
      graphPoint χ ((G.E true).chart.Z (-(t : ℂ))).im = (G.E true).chart.Z (-(t : ℂ)))
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) V)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hρ : ρ ∈ Ioc 0 G.Q.ρmax) (hR : ρ ≤ R)
    (hS : (2*max (G.Q.c₁/G.Q.m) 1)*ρ < S) (hCross : 0 < χ 0)
    (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (stopL stopU : Bool → ℝ)
    (hLower : -b ≤ ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper : ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im ≤ b)
    (hOrder : c64CentralLo G ≤ c64CentralHi G)
    (hNonreal : ∀ tip, (0:ℝ) ∉ Icc (c73SpliceLo G tip) (c73SpliceHi G tip)) :
    let w := d8AxisFixedWidth G.Q
    let ZL := (G.E false).chart.Z
    let ZU := (G.E true).chart.Z
    let yL := (ZL (-(G.Q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn ZU) (-(G.Q.t₀:ℂ))).im
    let gL := fun right => joinedPhysical (yL+w) (yL+4*w) (yL+2*w) w ρ right χ
      (d8ActualOldHorizontalBank G.Q ZL false right ρ)
    let gU := fun right y => joinedPhysical (yU+w) (yU+4*w) (yU+2*w) w ρ right
      (fun u => χ (-u)) (fun u => d8ActualOldHorizontalBank G.Q ZU true right ρ (-u)) (-y)
    (∀ right, D8StoppedLipLabelCarriers (G.N right) ZL ZU ρ G.Q.c₁ G.Q.C₁
      (stopL right) (stopU right) (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (fun y => χ y+sideSign right*ρ) (gU right)
      (yL+w) (yL+4*w) (-(yU+4*w)) (-(yU+w))) →
    ∀ (right tip : Bool) (child : Fin (G.R right (Sum.inr (some tip))).cells.count),
      let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr (some tip)),child⟩
      let A := d10StoppedSource G.E G.N G.R i
      ∀ tag : Option Bool,
        let bank := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c
          (upperVerticalGConstant a u h R lam ε) tag (A.point s)
        ContinuousOn bank A.support ∧ MemLp bank 2 (volume.restrict A.support) := by
  intro w ZL ZU yL yU gL gU hLabel right tip child
  let g : Bool → Bool → ℝ → ℝ := fun right tip => if tip then gU right else gL right
  have hLab := c107_middle_carriers_from_stopped_labels G ρ χ g stopL stopU
    (fun side => by simpa only [g,Bool.false_eq_true,if_true,if_false] using hLabel side)
  obtain ⟨_,hHeights⟩ := firstMode_native_central_splice_strict_tip_heights G hLower hUpper hOrder
  obtain ⟨hd₀,hL,hU⟩ := firstMode_fixed_splice_signed_offset_bounds DU DL hχL hχU hρ hR
  have hY : yU = -(ZU (-(G.Q.t₀:ℂ))).im := by
    change (conj (ZU (conj (-(G.Q.t₀:ℂ))))).im = _
    have hz : conj (-(G.Q.t₀:ℂ)) = -(G.Q.t₀:ℂ) := by simp
    rw [hz,Complex.conj_im]
  have hU₀ : -(yU+4*w)=c73SpliceLo G true := by
    rw [hY]
    simp only [c73SpliceLo,if_true,c64CentralHi]
    dsimp only [ZU,w]
    ring
  have hU₁ : -(yU+w)=c73SpliceHi G true := by
    rw [hY]
    simp only [c73SpliceHi,if_true]
    dsimp only [ZU,w]
    ring
  have hSigned (y : ℝ) (hy : y ∈ Icc (c73SpliceLo G tip) (c73SpliceHi G tip)) :
      min (G.Q.c₁*ρ/G.Q.M) ρ ≤ sideSign right*(g right tip y-χ y) ∧
      sideSign right*(g right tip y-χ y) ≤ (2*max (G.Q.c₁/G.Q.m) 1)*ρ := by
    cases tip
    · have hyl : y ∈ Icc (yL+w) (yL+4*w) := by
        simpa only [c73SpliceLo,c73SpliceHi,Bool.false_eq_true,if_false,c64CentralLo,yL,ZL,w] using hy
      simpa only [g,Bool.false_eq_true,if_false] using hL right y hyl
    · have hyy : y ∈ Icc (-(yU+4*w)) (-(yU+w)) := by rwa [hU₀,hU₁]
      simpa only [g,if_true] using hU right y hyy
  exact firstMode_native_splice_raw_bank_memLp_whole_support G HS hu hh hd hd₀ hS
    hCross haPhys hb₂ hDegree c hI right tip child (hLab.2 right tip)
    (hHeights tip).1 (hHeights tip).2 hSigned (fun hy => False.elim (hNonreal tip hy))

end
end Nuttall.DeficitII
