import Nuttall.DeficitICauchyActualStoppedHCentralPanes
import Nuttall.DeficitILensActualSeamOrder

namespace Nuttall.DeficitI
open Complex Set Filter Metric
open LensCommonCollar
open scoped Topology

/-- The actual fixed blend endpoints straddle the real axis. The
outer fixed-window endpoints (width 4w, not width w) are attained
in the original same-Q axis heights. A small closed band can
therefore be chosen without modifying either native carrier,
while avoiding any Cauchy test pole of nonzero height. -/
theorem d8ActualStoppedH_exists_real_middle_flux_band
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    {FU FU₁ FU₂ ZU₁ FL FL₁ FL₂ ZL₁ : ℂ→ℂ}
    (DU : Chart Q (E true).chart.tip FU FU₁ FU₂ (E true).chart.Z ZU₁ 1)
    (DL : Chart Q (E false).chart.tip FL FL₁ FL₂ (E false).chart.Z ZL₁ (-1))
    {a b ρ frameL frameR : ℝ} {χ : ℝ→ℝ} {p : ℂ}
    (hA : (E true).chart.tip.im=b) (hB : (E false).chart.tip.im= -b)
    (hDepth : Q.V*Q.S≤b) (hρb : ρ<b)
    (hχ : ContinuousAt χ 0) (hLeft : a<χ 0-ρ) (hL : frameL<χ 0-ρ) (hR : χ 0+ρ<frameR)
    (hp : p.im≠0) :
    let w := d8AxisFixedWidth Q
    let rL := ((E false).chart.Z (-(Q.t₀:ℂ))).im+4*w
    let rU := -(((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im+4*w)
    ∃ e>0,
      Icc (-e) e ⊆ Ioo rL rU ∧ Icc (-e) e ⊆ Ioo (-b+ρ) (b-ρ) ∧
      (∀ y∈Icc (-e) e, a≤χ y-ρ ∧ frameL<χ y-ρ ∧ χ y+ρ<frameR) ∧
      p.im∉Icc (-e) e := by
  intro w rL rU
  have hW := d8AxisFixedWidth_admissible Q
  have HL := d8Chart_axisWidthGuard DL hW.1 hW.2
  have HU := d8Chart_axisWidthGuard (d8Chart_conjugate DU) hW.1 hW.2
  simp only [neg_neg,one_mul] at HL HU
  let vL := ((E false).chart.Z (-(Q.t₀:ℂ))).im+w
  let vU := (((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im+w)
  have hvl : vL ≤ rL := by
    dsimp only [w,vL,rL]
    linarith only [hW.1]
  have hvu : vU ≤ -rU := by
    dsimp only [w,vU,rU]
    linarith only [hW.1]
  have haL : rL∈axisHeights Q (E false).chart.Z := HL.2.2.2.2.2 rL ⟨hvl,le_rfl⟩
  have haUr : -rU∈axisHeights Q (d8ConjugateChartFn (E true).chart.Z) :=
    HU.2.2.2.2.2 (-rU) ⟨hvu,by simp only [rU,w,neg_neg,le_refl]⟩
  rw [d8ConjChart_axisHeights] at haUr
  obtain ⟨y,hy,hyEq⟩ := haUr
  have hyEq' : y = rU := by
    change -y = -rU at hyEq
    linarith only [hyEq]
  have haU : rU∈axisHeights Q (E true).chart.Z := hyEq' ▸ hy
  have hS := actual_two_axis_seams_order DU DL hA hB hDepth haL haU
  let S : Set ℝ := {y | y∈Ioo rL rU ∧ y∈Ioo (-b+ρ) (b-ρ) ∧
      a<χ y-ρ ∧ frameL<χ y-ρ ∧ χ y+ρ<frameR ∧ abs y < abs p.im}
  have hS₀ : S∈𝓝 (0:ℝ) := by
    change ∀ᶠ y in 𝓝 (0:ℝ), y∈S
    have hB₀ : (-b+ρ)<0 := by linarith only [hρb]
    have hB₁ : 0<b-ρ := sub_pos.mpr hρb
    have hNeg : ContinuousAt (fun y : ℝ => χ y-ρ) 0 := hχ.sub continuousAt_const
    have hPos : ContinuousAt (fun y : ℝ => χ y+ρ) 0 := hχ.add continuousAt_const
    have hAbs : ∀ᶠ y : ℝ in 𝓝 (0:ℝ), abs y < abs p.im := by
      have t : ContinuousAt (fun y : ℝ => |y|) 0 := continuous_abs.continuousAt
      have hp₀ : |(0:ℝ)| < |p.im| := by simpa only [abs_zero] using abs_pos.mpr hp
      exact t.tendsto.eventually (Iio_mem_nhds hp₀)
    filter_upwards [Ioo_mem_nhds hS.1 hS.2.1,Ioo_mem_nhds hB₀ hB₁,
      hNeg.tendsto.eventually (Ioi_mem_nhds hLeft),
      hNeg.tendsto.eventually (Ioi_mem_nhds hL),
      hPos.tendsto.eventually (Iio_mem_nhds hR),hAbs] with y h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨t,ht,hBall⟩ := Metric.mem_nhds_iff.mp hS₀
  have hsub : Icc (-(t/2)) (t/2) ⊆ S := by
    intro y hy
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    have hy' : |y| ≤ t/2 := abs_le.mpr hy
    exact hy'.trans_lt (by linarith only [ht])
  refine ⟨t/2,half_pos ht,?_,?_,?_,?_⟩
  · intro y hy
    exact (hsub hy).1
  · intro y hy
    exact (hsub hy).2.1
  · intro y hy
    have H := (hsub hy).2.2
    exact ⟨H.1.le,H.2.1,H.2.2.1⟩
  · intro hp'
    exact (lt_irrefl _) (hsub hp').2.2.2.2.2

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_exists_real_middle_flux_band
