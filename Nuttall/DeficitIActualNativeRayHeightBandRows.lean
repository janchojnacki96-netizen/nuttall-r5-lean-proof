import Nuttall.DeficitIActualAugmentedOrderedHeightBand

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation
noncomputable section

/-- Exact height graph receipt for the two actual unbounded native
rays, without replacing them by arbitrary lines. At a regular band
their attachment height is an event, so there is precisely one
constant-real branch or no branch, with two zero jets. -/
theorem actual_native_ray_height_band_rows
    (E : Bool→CauchyLensEndpointAssemblyData) (tip : Bool)
    (hOut : (E tip).o=if tip then I else -I)
    {lo hi anchor : ℝ} (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ}
    (hGap : Disjoint (Ioo lo hi) H) (h0 : ((E tip).outRay 0).im∈H) :
    Nonempty (D8HeightBandArcRows ((E tip).analyticSource (Sum.inr none)).closedSource lo hi) := by
  let A := (E tip).chart.tip
  let ρ := (E tip).ρ
  let c := ((E tip).outRay 0).im
  let V := fun y : ℝ => if tip then c≤y else y≤c
  let source := ((E tip).analyticSource (Sum.inr none)).closedSource
  change Nonempty (D8HeightBandArcRows source lo hi)
  have hz0 : c∉Ioo lo hi := fun hc => Set.disjoint_left.mp hGap hc h0
  have hC : c = if tip then A.im+ρ else A.im-ρ := by
    dsimp only [c]
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
    rw [hOut]
    cases tip <;> simp [A,ρ,Complex.add_im,Complex.mul_im,sub_eq_add_neg]
  have hSource (z : ℂ) : z∈source ↔ V z.im ∧ z.re=A.re := by
    change z∈((E tip).analyticSource (Sum.inr none)).closedSource ↔ _
    rw [(E tip).ray_closedSource]
    constructor
    · rintro ⟨t,ht,rfl⟩
      have ht' : 0≤t := ht
      unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
      rw [hOut]
      cases tip
      · simp only [V,ite_false,Bool.false_eq_true,hC,Complex.add_im,Complex.mul_im,
          Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
          Complex.ofReal_re,Complex.ofReal_im]
        constructor
        · dsimp only [A,ρ]
          linarith only [ht']
        · ring
      · simp only [V,ite_true,hC,Complex.add_im,Complex.mul_im,
          Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
        constructor
        · dsimp only [A,ρ]
          linarith only [ht']
        · ring
    · rintro ⟨hz,hR⟩
      cases tip
      · have hz' : z.im≤A.im-ρ := by simpa only [V,hC,Bool.false_eq_true,ite_false] using hz
        refine ⟨A.im-ρ-z.im,sub_nonneg.mpr hz',?_⟩
        unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
        rw [hOut]
        apply Complex.ext
        · simpa [A,Complex.add_re,Complex.mul_re] using hR.symm
        · simp [A,ρ,Complex.add_im,Complex.mul_im] <;> ring
      · have hz' : A.im+ρ≤z.im := by simpa only [V,hC,ite_true] using hz
        refine ⟨z.im-(A.im+ρ),sub_nonneg.mpr hz',?_⟩
        unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
        rw [hOut]
        apply Complex.ext
        · simpa [A,Complex.add_re,Complex.mul_re] using hR.symm
        · simp [A,ρ,Complex.add_im,Complex.mul_im] <;> ring
  have hConst (y : ℝ) (hy : y∈Ioo lo hi) : V y ↔ V anchor := by
    cases tip
    · change y≤c ↔ anchor≤c
      constructor
      · intro hyc
        by_contra h
        exact hz0 ⟨hy.1.trans_le hyc,(lt_of_not_ge h).trans hAnchor.2⟩
      · intro hac
        by_contra h
        exact hz0 ⟨hAnchor.1.trans_le hac,(lt_of_not_ge h).trans hy.2⟩
    · change c≤y ↔ c≤anchor
      constructor
      · intro hcy
        by_contra h
        exact hz0 ⟨hAnchor.1.trans (lt_of_not_ge h),hcy.trans_lt hy.2⟩
      · intro hca
        by_contra h
        exact hz0 ⟨hy.1.trans (lt_of_not_ge h),hca.trans_lt hAnchor.2⟩
  by_cases hActive : V anchor
  · refine ⟨⟨1,fun _ _ => A.re,fun _ _ => 0,fun _ _ => 0,?_,?_,?_⟩⟩
    · exact fun _ y _ => ⟨hasDerivAt_const y _,hasDerivAt_const y _⟩
    · intro i y hy
      apply (hSource _).mpr
      rw [cartPoint_im,cartPoint_re]
      exact ⟨(hConst y hy).mpr hActive,rfl⟩
    · intro z hz _
      exact ⟨0,((hSource z).mp hz).2,fun i _ => Subsingleton.elim i 0⟩
  · refine ⟨⟨0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,?_,?_,?_⟩⟩
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
    · intro z hz hy
      exact (hActive ((hConst z.im hy).mp ((hSource z).mp hz).1)).elim

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_ray_height_band_rows
