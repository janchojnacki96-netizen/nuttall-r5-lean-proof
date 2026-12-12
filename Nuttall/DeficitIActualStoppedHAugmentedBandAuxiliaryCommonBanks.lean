import Nuttall.DeficitIActualStoppedHOldSourceSortedBankBundle
import Nuttall.DeficitIActualStoppedHSortedObliqueCommonOrdinary
import Nuttall.DeficitIActualStoppedHPositiveAxisPoint

namespace Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot LensCommonCollar
open CurvedQuarterRoot HomogeneousRow OuterLog SzegoLocalTubeBound PhysicalPhaseAdapter LowerEndpointGraph VerticalRoot
open LensHorizontalOverlap JumpAlgebra
open scoped Topology Interval
noncomputable section

set_option maxHeartbeats 2800000 in
/-- All nonnative rows of an actual complete square band have the
common sorted bank value consumed by the checked artificial-edge
cancellation. The four branches are literal old K, literal short
old vertical, positive-model axis, and one of the actual obliques. -/
theorem actual_stopped_H_one_augmented_band_auxiliary_common_banks
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ) (hTip : ∀ tip, (E tip).chart.tip.re=a) (hOut : ∀ tip, (E tip).o.re=0)
    {n : ℕ} (X : Fin (n+2)→ℝ→ℝ) (label : Fin n→D8AugmentedHeightParent E M RR)
    {lo hi α β : ℝ} (hα : lo<α) (hβ : β<hi) (k : Fin 2) :
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp k
    let mid := fun i : Fin n => i.castSucc.succ
    let bank := fun (i : Fin n) (y : ℝ) =>
      ∃ v : ℂ,
        Tendsto H (𝓝[{z : ℂ | z.re<X (mid i) z.im}] (cartPoint (X (mid i) y) y)) (𝓝 v) ∧
        Tendsto H (𝓝[{z : ℂ | X (mid i) z.im<z.re}] (cartPoint (X (mid i) y) y)) (𝓝 v)
    (∀ i y, y∈Ioo lo hi → cartPoint (X (mid i) y) y∈d8AugmentedHeightParentCarrier E M RR D C₁ b χ (label i)) →
    (∀ y∈Icc α β, y≠ -b ∧ y≠b) →
    (∀ y∈Ioo (-b) b, a<χ y) →
    (∀ y∈Icc α β, y∈Ioo (-b) b → ∃ v : ℂ,
      Tendsto H (𝓝[betweenCuts a b χ] (cartPoint (χ y) y)) (𝓝 v) ∧
      Tendsto H (𝓝[rightPatch a b χ] (cartPoint (χ y) y)) (𝓝 v)) →
    (∀ tip y, y∈Icc α β → cartPoint a y∈actualOriginalVerticalDiskPiece E tip → ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<a}] (cartPoint a y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | a<z.re}] (cartPoint a y)) (𝓝 v)) →
    (∀ i tip y, label i=Sum.inr (some (Sum.inr (tip,none))) → y∈Icc α β →
      AnalyticAt ℂ H (cartPoint (X (mid i) y) y)) →
    (∀ i tip s y, label i=Sum.inr (some (Sum.inr (tip,some s))) → y∈Icc α β → bank i y) →
    ∀ i tag, label i=Sum.inr tag → ∀ y∈Icc α β, bank i y := by
  intro H mid bank hRows hEnds hχ hK hV hP hO i tag hTag y hy
  have hY : y∈Ioo lo hi := ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hW (t : ℝ) (ht : t∈Ioo lo hi) :
      cartPoint (X (mid i) t) t∈d8AugmentedHeightParentCarrier E M RR D C₁ b χ (Sum.inr tag) := by
    rw [←hTag]
    exact hRows i t ht
  cases tag with
  | none =>
    have hCut (t : ℝ) (ht : t∈Ioo lo hi) : t∈Icc (-b) b ∧ X (mid i) t=χ t := by
      have hP : cartPoint (X (mid i) t) t∈curvedCut b χ := hW t ht
      simpa only [curvedCut,mem_setOf_eq,cartPoint_im,cartPoint_re] using hP
    have hyI : y∈Ioo (-b) b :=
      ⟨lt_of_le_of_ne (hCut y hY).1.1 (hEnds y hy).1.symm,
       lt_of_le_of_ne (hCut y hY).1.2 (hEnds y hy).2⟩
    have hx : X (mid i) =ᶠ[𝓝 y] χ := by
      filter_upwards [Ioo_mem_nhds hY.1 hY.2] with t ht
      exact (hCut t ht).2
    obtain ⟨hW,hE⟩ := actual_K_sorted_strict_side_filters (X:=X (mid i))
      (Swest:={z : ℂ | z.re<X (mid i) z.im}) (Seast:={z : ℂ | X (mid i) z.im<z.re})
      hyI (hχ y hyI) hx (fun _ hz => hz) (fun _ hz => hz)
    obtain ⟨v,hW',hE'⟩ := hK y hy hyI
    dsimp only [bank]
    rw [(hCut y hY).2]
    exact ⟨v,hW'.mono_left hW,hE'.mono_left hE⟩
  | some tag =>
    cases tag with
    | inl tip =>
      have hAll (t : ℝ) (ht : t∈Ioo lo hi) : X (mid i) t=a := by
        obtain ⟨s,hs,he⟩ := (show cartPoint (X (mid i) t) t∈actualOriginalVerticalDiskPiece E tip from hW t ht)
        have hr := congrArg Complex.re he
        simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hTip tip,
          hOut tip,zero_mul,mul_zero,sub_zero,add_zero,cartPoint_re] using hr.symm
      let P := cartPoint a y
      have hP : P∈actualOriginalVerticalDiskPiece E tip := by
        have hh : cartPoint (X (mid i) y) y∈actualOriginalVerticalDiskPiece E tip := hW y hY
        simpa only [P,hAll y hY] using hh
      have him : Tendsto Complex.im (𝓝 P) (𝓝 y) := by
        have h : Tendsto Complex.im (𝓝 P) (𝓝 P.im) :=
          (Complex.continuous_im.continuousAt : ContinuousAt Complex.im P).tendsto
        simpa only [P,cartPoint_im] using h
      have hh : ∀ᶠ z in 𝓝 P, X (mid i) z.im=a :=
        (him.eventually (Ioo_mem_nhds hY.1 hY.2)).mono (fun z ht => hAll z.im ht)
      have hl : 𝓝[{z : ℂ | z.re<X (mid i) z.im}] P ≤ 𝓝[{z : ℂ | z.re<a}] P := by
        refine le_inf nhdsWithin_le_nhds ?_
        rw [Filter.le_principal_iff]
        filter_upwards [hh.filter_mono nhdsWithin_le_nhds,
          (self_mem_nhdsWithin : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | z.re<X (mid i) z.im}] P, z.re<X (mid i) z.im)] with z hz h
        change z.re<a
        simpa only [hz] using h
      have hr : 𝓝[{z : ℂ | X (mid i) z.im<z.re}] P ≤ 𝓝[{z : ℂ | a<z.re}] P := by
        refine le_inf nhdsWithin_le_nhds ?_
        rw [Filter.le_principal_iff]
        filter_upwards [hh.filter_mono nhdsWithin_le_nhds,
          (self_mem_nhdsWithin : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | X (mid i) z.im<z.re}] P, X (mid i) z.im<z.re)] with z hz h
        change a<z.re
        simpa only [hz] using h
      obtain ⟨v,hl',hr'⟩ := hV tip y hy hP
      dsimp only [bank]
      rw [hAll y hY]
      exact ⟨v,hl'.mono_left hl,hr'.mono_left hr⟩
    | inr tag =>
      obtain ⟨tip,s⟩ := tag
      cases s with
      | none =>
        have hc := (hP i tip y hTag hy).continuousAt.tendsto
        exact ⟨_,hc.mono_left nhdsWithin_le_nhds,hc.mono_left nhdsWithin_le_nhds⟩
      | some s => exact hO i tip s y hTag hy

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_one_augmented_band_auxiliary_common_banks
