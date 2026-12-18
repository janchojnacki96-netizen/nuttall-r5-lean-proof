import Nuttall.DeficitIIFirstModeNativeMiddleFlux
import Nuttall.DeficitIActualStoppedNativeSortedNormalSideFilter


namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound

open scoped Topology Matrix Interval

noncomputable section

set_option autoImplicit false

/-- On an actual native middle/splice cell the height is increasing.
The two simultaneous ordinary banks of that row then give the signed
normal banks at the same point, without choosing an orientation. -/
theorem firstMode_native_middle_normal_of_banks
    (G : D10ActualStoppedContour)
    (right : Bool) (splice : Option Bool)
    (child : Fin (G.R right (Sum.inr splice)).cells.count)
    {g : ℝ → ℝ} {gLo gHi speed : ℝ}
    (hBudget : CauchyPhysicalGraphHeightBudget
      (G.R right (Sum.inr splice)).parentPoint g
      (G.R right (Sum.inr splice)).parentLength gLo gHi speed)
    (circle : Bool → ℝ)
    {l r : ℝ} (hLR : l < r)
    (X : ℝ → ℝ) (s X₁ : ℝ)
    (H : ℂ → D8Row) (Hp Hm : D8Row) :
    let src : D8StoppedArcIndex G.E G.N G.R :=
      ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents G.E G.N G.R) src
    let orient := d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) src.1
    Icc l r ⊆ A.support →
    s ∈ Ioo l r →
    HasDerivAt A.point (A.tangent s) s →
    (A.tangent s).im ≠ 0 →
    (A.point s).re = X (A.point s).im →
    HasDerivAt X X₁ (A.point s).im →
    (A.tangent s).re = X₁ * (A.tangent s).im →
    (∀ k : Fin 2,
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | z.re < X z.im}] (A.point s)) (𝓝 (Hp.ofLp k)) ∧
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | X z.im < z.re}] (A.point s)) (𝓝 (Hm.ofLp k))) →
    ∀ k : Fin 2,
      Tendsto (fun v => (H (openedLipPhysicalNormal (A.point s)
        (A.tangent s) orient v)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 (Hp.ofLp k)) ∧
      Tendsto (fun v => (H (openedLipPhysicalNormal (A.point s)
        (A.tangent s) (-orient) v)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 (Hm.ofLp k)) := by
  intro src A orient hSupport hs hJet hne hX hD hTan hBanks k
  let Rm := G.R right (Sum.inr splice)
  have hCell : CauchyNativeParentArcCell
      A Rm.parentPoint Rm.parentTangent Rm.parentLength (Rm.start child)
      Rm.curvature Rm.length := Rm.chart child
  have hMono : StrictMonoOn (fun s => (A.point s).im) (Icc l r) :=
    (native_height_child_strictMono hBudget hCell).mono hSupport
  have hDY : HasDerivAt (fun s => (A.point s).im) (A.tangent s).im s := by
    simpa only [Function.comp_def, Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hJet
  have hNonneg : 0 ≤ derivWithin (fun s => (A.point s).im) (Icc l r) s :=
    hMono.monotoneOn.derivWithin_nonneg
  rw [hDY.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hLR _ (Ioo_subset_Icc_self hs))] at hNonneg
  have hv : 0 < (A.tangent s).im := lt_of_le_of_ne hNonneg (Ne.symm hne)
  have ho : orient = 1 := rfl
  have hw : 0 < orient * (A.tangent s).im := by simpa only [ho,one_mul] using hv
  have hn : ¬ 0 < (-orient) * (A.tangent s).im := by
    rw [neg_mul]
    linarith only [hw]
  have hW := actual_stopped_native_sorted_normal_side_filter G.E G.N G.R src
    s orient X X₁ hX hD hTan (ne_of_gt hw)
  have hE := actual_stopped_native_sorted_normal_side_filter G.E G.N G.R src
    s (-orient) X X₁ hX hD hTan (by rw [neg_mul]; exact neg_ne_zero.mpr (ne_of_gt hw))
  change Tendsto _ _ (𝓝[{z : ℂ | if 0 < orient * (A.tangent s).im
    then z.re < X z.im else X z.im < z.re}] (A.point s)) at hW
  change Tendsto _ _ (𝓝[{z : ℂ | if 0 < (-orient) * (A.tangent s).im
    then z.re < X z.im else X z.im < z.re}] (A.point s)) at hE
  exact ⟨(hBanks k).1.comp (by simpa only [if_pos hw] using hW),
    (hBanks k).2.comp (by simpa only [if_neg hn] using hE)⟩

end
end Nuttall.DeficitII
