import Nuttall.DeficitICauchyNativeExteriorRayHeight
import Nuttall.DeficitICauchyEndpointFramePair
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Connected

/-! Geometry for a literal exterior selector: a neighborhood of any
strictly positive point on either native outward ray belongs to an
unbounded complementary component of the finite barriers. The turned
lips are not assumed to lie below the circle's extreme heights. -/

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology

namespace Nuttall.DeficitI

/-- Only the finite geometric barriers, not the two final vertical
rays. The optional K can be the original physical cut. This set is
not a definition of either lens interior. -/
def d8NativeFiniteLensBarrier (E : Bool → CauchyLensEndpointAssemblyData)
    (Lip : Bool → Set ℂ) (K : Set ℂ) : Set ℂ :=
  (⋃ i, Metric.closedBall (E i).chart.tip (E i).ρ) ∪ ((⋃ bank, Lip bank) ∪ K)

private theorem d8NativeRay_outRay_point
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (i : Bool) {s : ℝ} (hs : 0 < s) :
    (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
      (d8NativeExteriorRayIndex E M R i)).point s = (E i).outRay s := by
  rw [d8NativeExteriorRay_source_eq]
  exact (E i).analyticSource_point (.inr none) (show s ∈ Ioi (0:ℝ) from hs)

private theorem d8NativeRay_collar_eq (E : Bool → CauchyLensEndpointAssemblyData)
    (i b : Bool) :
    d8StoppedCollarCarrier E i b =
      ((E i).analyticSource (.inr (some (Bool.xor i b)))).closedSource :=
  ((E i).collar_closedSource (Bool.xor i b)).symm

set_option maxHeartbeats 1000000 in
theorem d8NativeFiniteLensBarrier_isClosed {ι : Type*} [Fintype ι]
    (E : Bool → CauchyLensEndpointAssemblyData) (M : Bool → ι → CauchyAnalyticSource)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ b, Lip b = ((d8StoppedCollarCarrier E false b ∪ d8StoppedCollarCarrier E true b) ∪
      ⋃ i, (M b i).closedSource))
    {K : Set ℂ} (hK : IsClosed K) : IsClosed (d8NativeFiniteLensBarrier E Lip K) := by
  have hClosed (A : CauchyAnalyticSource) : IsClosed A.closedSource := by
    unfold CauchyAnalyticSource.closedSource
    exact isClosed_closure
  have hL (b : Bool) : IsClosed (Lip b) := by
    rw [hLip b,d8NativeRay_collar_eq E false b,d8NativeRay_collar_eq E true b]
    exact ((hClosed _).union (hClosed _)).union
      (isClosed_iUnion_of_finite fun i => hClosed (M b i))
  exact (isClosed_iUnion_of_finite fun _ : Bool => Metric.isClosed_closedBall).union
    ((isClosed_iUnion_of_finite hL).union hK)

private theorem d8NativeRay_outRay_not_mem_lip {ι : Type*}
    (E : Bool → CauchyLensEndpointAssemblyData) (M : Bool → ι → CauchyAnalyticSource)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ b, Lip b = ((d8StoppedCollarCarrier E false b ∪ d8StoppedCollarCarrier E true b) ∪
      ⋃ i, (M b i).closedSource))
    (hOpp : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hRays : ∀ tip b i,
      Disjoint ((E tip).analyticSource (.inr none)).closedSource (M b i).closedSource)
    (tip b : Bool) {s : ℝ} (hs : 0 < s) :
    (E tip).outRay s ∉ Lip b := by
  have hRay : (E tip).outRay s ∈ ((E tip).analyticSource (.inr none)).closedSource := by
    rw [(E tip).ray_closedSource]
    exact mem_image_of_mem _ hs.le
  have hFr (i : Bool) (c : CauchyLensEndpointPiece) :
      ((E i).analyticSource c).closedSource ⊆ (E i).closedEnvelope :=
    fun _ hz => Or.inr (mem_iUnion_of_mem c hz)
  have hDir {i j : Bool} (hne : i ≠ j) : Disjoint (E i).closedEnvelope (E j).closedEnvelope := by
    cases i <;> cases j
    · exact (hne rfl).elim
    · exact hOpp.symm
    · exact hOpp
    · exact (hne rfl).elim
  have hCollar (i : Bool) : (E tip).outRay s ∉ d8StoppedCollarCarrier E i b := by
    rw [d8NativeRay_collar_eq]
    by_cases he : tip = i
    · subst i
      have hn : (Sum.inr none : CauchyLensEndpointPiece) ≠ .inr (some (Bool.xor tip b)) := by simp
      have ht : s ∈ (E tip).interior (.inr none) := hs
      have H := (E tip).analyticSource_offdiag_anchor hn ht
      rw [(E tip).analyticSource_point (.inr none) ((E tip).interior_subset _ ht)] at H
      exact H
    · exact fun h => Set.disjoint_left.mp (hDir he) (hFr _ _ hRay) (hFr _ _ h)
  rw [hLip b]
  rintro ((hL|hU)|hM)
  · exact hCollar false hL
  · exact hCollar true hU
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hM
    exact Set.disjoint_left.mp (hRays tip b i) hRay hi

set_option maxHeartbeats 1750000 in
theorem d8NativeExteriorRay_eventually_unbounded_component
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    {a b ρ : ℝ} (hb : 0 ≤ b)
    (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a (if i then b else -b))
    (hOut : ∀ i, (E i).o = if i then I else -I)
    (hRadius : ∀ i, (E i).ρ = ρ)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ b, Lip b = ((d8StoppedCollarCarrier E false b ∪ d8StoppedCollarCarrier E true b) ∪
      ⋃ i, (M b i).closedSource))
    (hOpp : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hRays : ∀ tip b i,
      Disjoint ((E tip).analyticSource (.inr none)).closedSource (M b i).closedSource)
    {K G : Set ℂ} (hK : IsClosed K) (hKheight : ∀ z ∈ K, |z.im| ≤ b)
    (hG : G ⊆ d8NativeFiniteLensBarrier E Lip K)
    (i j : Bool) {s : ℝ} (hs : 0 < s) :
    let k := d8NativeExteriorRayIndex E M R i
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) k
    let e := d8StoppedContourOrientation circle kind k.1
    let W (h : ℝ) := A.point s+((((e*physicalMellinBankSign j)*h:ℝ):ℂ)*I)*A.tangent s
    ∀ᶠ h in 𝓝[>] (0:ℝ), W h ∉ G ∧ ¬ Bornology.IsBounded (connectedComponentIn Gᶜ (W h)) := by
  intro k A e W
  let B := d8NativeFiniteLensBarrier E Lip K
  let O := (E i).outRay
  have hρ : 0 ≤ ρ := (hRadius i) ▸ (E i).ρ_pos.le
  have hH (t : ℝ) (ht : 0 < t) : |(O t).im| = b+(t+ρ) := by
    have H := d8NativeExteriorRay_normal_abs_im E M R circle kind hb hρ hTip hOut hRadius i j t 0 ht
    dsimp only at H
    simpa only [mul_zero,Complex.ofReal_zero,zero_mul,add_zero,
      d8NativeRay_outRay_point E M R i ht] using H
  have hTail (t : ℝ) (ht : 0 < t) : O t ∉ B := by
    have hIm : b+ρ < |(O t).im| := by linarith only [hH t ht,ht]
    obtain ⟨hND,hNK⟩ :=
      d8NativeExteriorRay_aboveHeight_outside_disks_and_strip E hb hTip hRadius hIm hKheight
    rintro (hDisk|(hL|hC))
    · exact hND hDisk
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hL
      exact d8NativeRay_outRay_not_mem_lip E M Lip hLip hOpp hRays i l ht hl
    · exact hNK hC
  have hClose := d8NativeFiniteLensBarrier_isClosed E M Lip hLip hK
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp
    (hClose.isOpen_compl.mem_nhds (show O s ∈ Bᶜ from hTail s hs))
  let P := O '' Ici s
  let U := Metric.ball (O s) ε ∪ P
  have hP₀ : O s ∈ P := mem_image_of_mem O (Set.mem_Ici.mpr le_rfl)
  have hPsub : P ⊆ Bᶜ := by
    rintro z ⟨t,ht,rfl⟩
    exact hTail t (hs.trans_le ht)
  have hUSub : U ⊆ Gᶜ :=
    (union_subset hBall hPsub).trans (compl_subset_compl.mpr hG)
  have hOc : Continuous O := by
    unfold O CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
    fun_prop
  have hPCon : IsPreconnected P := isPreconnected_Ici.image O hOc.continuousOn
  have hUCon : IsPreconnected U := IsPreconnected.union (O s)
    (Metric.mem_ball_self hε) hP₀ (convex_ball _ _).isPreconnected hPCon
  have hUnb : ¬ Bornology.IsBounded U := by
    intro hUB
    obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hUB
    let t := max s (C+1)
    have ht : s ≤ t := le_max_left _ _
    have htC : C+1 ≤ t := le_max_right _ _
    have hU : O t ∈ U := Or.inr (mem_image_of_mem _ ht)
    have hN := (Complex.abs_im_le_norm (O t)).trans (hC _ hU)
    have hHt := hH t (hs.trans_le ht)
    linarith only [hN,hHt,htC,hb,hρ]
  have hW : Continuous W := by
    unfold W
    fun_prop
  have hW₀ : W 0 = O s := by
    simp only [W,mul_zero,Complex.ofReal_zero,zero_mul,add_zero,O]
    exact d8NativeRay_outRay_point E M R i hs
  have hLim : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 (O s)) := by
    rw [← hW₀]
    exact (hW.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hLim.eventually (Metric.ball_mem_nhds (O s) hε)] with h hh
  have hMem : W h ∈ U := Or.inl hh
  exact ⟨hUSub hMem,fun hBd => hUnb (hBd.subset
    (hUCon.subset_connectedComponentIn hMem hUSub))⟩

end Nuttall.DeficitI
