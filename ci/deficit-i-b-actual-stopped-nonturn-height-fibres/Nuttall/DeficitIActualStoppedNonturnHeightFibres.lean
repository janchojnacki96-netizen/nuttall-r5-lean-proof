import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitICauchyLensParallelHeight
import Nuttall.DeficitICauchyPhysicalMonotoneHeightGraph
import Nuttall.DeficitICauchyLensEndpointAssembly

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation LensEndpointAngles LensCommonCollar
open scoped Interval
noncomputable section

/-- The actual central continuation of a stopped lip contributes exactly
one graph point at each of its regular band heights. Its inverse is
literally physical height, so there is no branch or frame choice. -/
theorem actual_stopped_central_lip_height_fibre
    {M : D8StoppedLipParent→CauchyAnalyticSource}
    {ZL ZU : ℂ→ℂ} {ρ c₁ C₁ stopL stopU : ℝ} {jL jU : Bool}
    {gL c gU : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (hC : D8StoppedLipLabelCarriers M ZL ZU ρ c₁ C₁ stopL stopU jL jU
      gL c gU lL rL u₀ u₁) (z : ℂ) :
    z∈(M (Sum.inr (none : Option Bool))).closedSource ↔
      z.im∈Icc rL u₀ ∧ z.re=c z.im := by
  have hre (y : ℝ) : (LensHorizontalOverlap.graphPoint c y).re=c y := by
    simp [LensHorizontalOverlap.graphPoint,Complex.add_re,Complex.mul_re]
  have him (y : ℝ) : (LensHorizontalOverlap.graphPoint c y).im=y := by
    simp [LensHorizontalOverlap.graphPoint,Complex.add_im,Complex.mul_im]
  rw [hC.centralMiddle]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(him y).symm ▸ hy,by rw [hre,him]⟩
  · intro hz
    refine ⟨z.im,hz.1,?_⟩
    exact Complex.ext ((hre _).trans hz.2.symm) (him _)

set_option maxHeartbeats 2000000 in
/-- Each literal stopped parallel branch, unlike the adjacent turn,
has exactly one monotone height graph. The certified signed increment
determines ascending versus descending orientation. -/
theorem actual_stopped_parallel_lip_height_fibre
    {q : LensCommonCollar.Scales} {A : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q A F FPrime FSecond Z ZPrime σ)
    (side : Bool) {m lo stop : ℝ}
    (hm : 0 ≤ m) (hlo : m<lo) (hOrd : lo ≤ stop) (hCap : stop ≤ q.S)
    (M : D8StoppedLipParent→CauchyAnalyticSource) (tip : Bool)
    (hLiteral : (M (Sum.inl (tip,true))).closedSource =
      Z '' (lensHorizontal m side '' Icc lo stop)) :
    let P := fun r : ℝ => Z (lensHorizontal m side r)
    let H := fun r : ℝ => (P r).im
    let J := uIcc (H lo) (H stop)
    ∃ inv : ℝ→ℝ, ContinuousOn inv J ∧
      (∀ y∈J, inv y∈Icc lo stop ∧ H (inv y)=y) ∧
      (∀ r∈Icc lo stop, H r∈J ∧ inv (H r)=r) ∧
      (∀ z : ℂ, z∈(M (Sum.inl (tip,true))).closedSource ↔
        z.im∈J ∧ z.re=(P (inv z.im)).re) := by
  intro P H J
  have hP : ContinuousOn P (Icc lo stop) := by
    intro t ht
    have ht' := hlo.trans_le ht.1
    have hNorm : ‖lensHorizontal m side t‖=t := by
      rw [← lensBeta_polar_eq_horizontal m t side hm ht']
      exact lensPoint_norm t side _ (hm.trans_lt ht').le
    have hMem : lensHorizontal m side t∈closedBall (0:ℂ) q.S := by
      simpa only [Metric.mem_closedBall,dist_zero_right,hNorm] using ht.2.trans hCap
    exact (((D.inverse _ hMem).1.continuousAt).comp
      (lensHorizontal_jet m t side hm ht').1.continuousAt).continuousWithinAt
  have hMon : StrictMonoOn H (Icc lo stop) ∨ StrictAntiOn H (Icc lo stop) := by
    rcases D.sign with hs|hs
    · right
      intro u hu v hv huv
      have hi := d8PhysicalParallelLens_signedHeight_increment D side hm hlo hCap hu hv huv.le
      rw [hs] at hi
      have hh := mul_pos q.my_pos (sub_pos.mpr huv)
      change H v<H u
      dsimp only [H,P]
      linarith only [hi,hh]
    · left
      intro u hu v hv huv
      have hi := d8PhysicalParallelLens_signedHeight_increment D side hm hlo hCap hu hv huv.le
      rw [hs] at hi
      have hh := mul_pos q.my_pos (sub_pos.mpr huv)
      change H u<H v
      dsimp only [H,P]
      linarith only [hi,hh]
  obtain ⟨inv,hInvC,hR,hL,hG⟩ := physical_monotone_height_piece_graph hOrd hP hMon
  refine ⟨inv,hInvC,hR,hL,?_⟩
  intro z
  rw [hLiteral,← Set.image_comp]
  change z∈P '' Icc lo stop ↔ _
  rw [hG]
  rfl

/-- A literal frame outward ray is one vertical graph, not an extra
circle chart. The same radial parameter is uniquely recovered from
the height; its starting height is the sole ray endpoint event. -/
theorem actual_stopped_outward_ray_height_fibre
    (E : CauchyLensEndpointAssemblyData) (sign : ℝ) (hs : sign=1 ∨ sign= -1)
    (hDir : E.o=(sign:ℂ)*I) (z : ℂ) :
    let t := sign*(z.im-E.chart.tip.im)-E.ρ
    z∈E.outRay '' Ici (0:ℝ) ↔
      z.re=E.chart.tip.re ∧ 0 ≤ t ∧
      ∃! s : ℝ, 0 ≤ s ∧ E.outRay s=z := by
  intro t
  have hSq : sign*sign=1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  have hRe (s : ℝ) : (E.outRay s).re=E.chart.tip.re := by
    simp [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hDir,
      Complex.add_re,Complex.mul_re,Complex.mul_im]
  have hIm (s : ℝ) : (E.outRay s).im=E.chart.tip.im+sign*(E.ρ+s) := by
    simp [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hDir,
      Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hRecover (s : ℝ) (he : E.outRay s=z) : t=s := by
    have hi := congrArg Complex.im he
    rw [hIm] at hi
    change sign*(z.im-E.chart.tip.im)-E.ρ=s
    rw [← hi]
    nlinarith only [congrArg (fun x : ℝ => x*(E.ρ+s)) hSq]
  constructor
  · rintro ⟨s,hs',he⟩
    refine ⟨he ▸ hRe s,(hRecover s he).symm ▸ hs',s,⟨hs',he⟩,?_⟩
    intro v hv
    exact (hRecover v hv.2).symm.trans (hRecover s he)
  · rintro ⟨_,_,s,hs',_⟩
    exact ⟨s,hs'.1,hs'.2⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_central_lip_height_fibre
#print axioms Nuttall.DeficitI.actual_stopped_parallel_lip_height_fibre
#print axioms Nuttall.DeficitI.actual_stopped_outward_ray_height_fibre
