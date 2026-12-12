import Nuttall.DeficitIActualNativeRayActiveHeightInverse

/-! Keep the true affine inverse with the actual ray graph row.
A gap may start at the attachment, where the ray's measure support
is open. Only the strict parameter fragment is in that support. -/
namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem actual_native_ray_height_band_rows_with_fragments
    (E : CauchyLensEndpointAssemblyData) (tip : Bool)
    (hOut : E.o=if tip then I else -I)
    {lo hi anchor : ℝ} (ha : anchor∈Ioo lo hi) {H : Set ℝ}
    (hGap : Disjoint (Ioo lo hi) H) (hEvent : (E.outRay 0).im∈H)
    (hLo : lo∈H) (hHi : hi∈H) :
    let A := E.analyticSource (Sum.inr none)
    let c := (E.outRay 0).im
    let active := if tip then c≤anchor else anchor≤c
    let y := fun s : ℝ => (A.point s).im
    ∃ rows : D8HeightBandArcRows A.closedSource lo hi,
      (active → rows.count=1) ∧ (¬active → rows.count=0) ∧
      ∀ i : Fin rows.count, ∃ (l r : ℝ) (inv : ℝ→ℝ),
        Ioo l r ⊆ A.support ∧ l < r ∧ y l∈H ∧ y r∈H ∧
        Disjoint (Ioo l r) (y ⁻¹' H) ∧
        (StrictMonoOn y (Icc l r) ∨ StrictAntiOn y (Icc l r)) ∧
        ∀ v∈Ioo lo hi,
          inv v∈Ioo l r ∧ y (inv v)=v ∧ A.point (inv v)=cartPoint (rows.X i v) v ∧
          rows.X₁ i v=(A.tangent (inv v)).re/(A.tangent (inv v)).im ∧
          (A.tangent (inv v)).im≠0 ∧ HasDerivAt inv ((A.tangent (inv v)).im)⁻¹ v := by
  intro A c active y
  classical
  have hc : c∉Ioo lo hi := fun hh => Set.disjoint_left.mp hGap hh hEvent
  have hSupp : A.support=Ioi (0:ℝ) := by
    change (E.analyticSource (Sum.inr none)).support=_
    rw [E.analyticSource_support]
    rfl
  have hPoint (s : ℝ) : A.point s = E.outRay s := by
    change cauchySeparatedLine (E.outRay 0) E.o s = E.outRay s
    have he : E.outRay s - E.outRay 0 = (s:ℂ)*E.o := by
      simpa only [CauchyLensEndpointAssemblyData.outRay,sub_zero] using
        cauchyCircleOutRay_sub E.chart.tip E.o E.ρ 0 s
    unfold cauchySeparatedLine
    rw [←he]
    ring
  have hY (s : ℝ) : y s = if tip then c+s else c-s := by
    change (cauchySeparatedLine (E.outRay 0) E.o s).im = _
    unfold cauchySeparatedLine
    rw [hOut]
    cases tip <;> simp [c,Complex.add_im,Complex.mul_im] <;> ring
  have hR (s : ℝ) : (A.point s).re=E.chart.tip.re := by
    rw [hPoint]
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
    rw [hOut]
    cases tip <;> simp [Complex.add_re,Complex.mul_re]
  have hSource {z : ℂ} (hz : z∈A.closedSource) :
      z.re=E.chart.tip.re ∧ (if tip then c≤z.im else z.im≤c) := by
    change z∈(E.analyticSource (Sum.inr none)).closedSource at hz
    rw [E.ray_closedSource] at hz
    obtain ⟨s,hs,he⟩ := hz
    have hp : A.point s = z := (hPoint s).trans he
    have hs₀ : 0≤s := hs
    refine ⟨(congrArg Complex.re hp).symm.trans (hR s),?_⟩
    rw [←hp]
    change if tip then c≤y s else y s≤c
    rw [hY]
    cases tip <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith only [hs₀]
  have hSame (v : ℝ) (hv : v∈Ioo lo hi) :
      (if tip then c≤v else v≤c) ↔ active := by
    cases tip
    · change v≤c ↔ anchor≤c
      constructor
      · intro hvc
        by_contra h
        exact hc ⟨hv.1.trans_le hvc,(lt_of_not_ge h).trans ha.2⟩
      · intro hac
        by_contra h
        exact hc ⟨ha.1.trans_le hac,(lt_of_not_ge h).trans hv.2⟩
    · change c≤v ↔ c≤anchor
      constructor
      · intro hcv
        by_contra h
        exact hc ⟨ha.1.trans (lt_of_not_ge h),hcv.trans_lt hv.2⟩
      · intro hca
        by_contra h
        exact hc ⟨hv.1.trans (lt_of_not_ge h),hca.trans_lt ha.2⟩
  by_cases hActive : active
  · let inv : ℝ→ℝ := if tip then (fun v => v-c) else (fun v => c-v)
    let l := if tip then lo-c else c-hi
    let r := if tip then hi-c else c-lo
    have hInv (v : ℝ) (hv : v∈Ioo lo hi) :
        inv v∈A.support ∧ A.point (inv v)=cartPoint E.chart.tip.re v ∧
          (A.tangent (inv v)).re=0 ∧ (A.tangent (inv v)).im≠0 ∧
          HasDerivAt inv ((A.tangent (inv v)).im)⁻¹ v :=
      actual_native_ray_active_height_inverse E tip hOut ha hGap hEvent hActive v hv
    let rows : D8HeightBandArcRows A.closedSource lo hi :=
      { count := 1
        X := fun _ _ => E.chart.tip.re
        X₁ := fun _ _ => 0
        X₂ := fun _ _ => 0
        jet := fun _ v _ => ⟨hasDerivAt_const v _,hasDerivAt_const v _⟩
        point := by
          intro i v hv
          obtain ⟨hP,he,_⟩ := hInv v hv
          change cartPoint E.chart.tip.re v∈A.closedSource
          rw [←he]
          exact subset_closure ⟨inv v,hP,rfl⟩
        complete := by
          intro z hz _
          exact ⟨0,(hSource hz).1,fun i _ => Subsingleton.elim i 0⟩ }
    have hl₀ : 0≤l := by
      cases tip
      · change 0≤c-hi
        apply sub_nonneg.mpr
        change anchor≤c at hActive
        by_contra hn
        exact hc ⟨ha.1.trans_le hActive,lt_of_not_ge hn⟩
      · change 0≤lo-c
        apply sub_nonneg.mpr
        change c≤anchor at hActive
        by_contra hn
        exact hc ⟨lt_of_not_ge hn,hActive.trans_lt ha.2⟩
    have hlr : l < r := by
      cases tip <;> simp only [l,r,Bool.false_eq_true,if_false,if_true] <;>
        linarith only [ha.1,ha.2]
    have hOpen : Ioo l r ⊆ A.support := by
      rw [hSupp]
      intro s hs
      exact hl₀.trans_lt hs.1
    have hLeft : y l∈H := by
      rw [hY]
      cases tip
      · have he : c-l=hi := by change c-(c-hi)=hi; ring
        simpa only [Bool.false_eq_true,if_false,he] using hHi
      · have he : c+l=lo := by change c+(lo-c)=lo; ring
        simpa only [if_true,he] using hLo
    have hRight : y r∈H := by
      rw [hY]
      cases tip
      · have he : c-r=lo := by change c-(c-lo)=lo; ring
        simpa only [Bool.false_eq_true,if_false,he] using hLo
      · have he : c+r=hi := by change c+(hi-c)=hi; ring
        simpa only [if_true,he] using hHi
    have hBand (s : ℝ) (hs : s∈Ioo l r) : y s∈Ioo lo hi := by
      rw [hY]
      cases tip
      · change c-hi < s ∧ s < c-lo at hs
        change c-s∈Ioo lo hi
        exact ⟨by linarith only [hs.2],by linarith only [hs.1]⟩
      · change lo-c < s ∧ s < hi-c at hs
        change c+s∈Ioo lo hi
        exact ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
    refine ⟨rows,fun _ => rfl,fun hn => (hn hActive).elim,?_⟩
    intro i
    refine ⟨l,r,inv,hOpen,hlr,hLeft,hRight,?_,?_,?_⟩
    · exact Set.disjoint_left.mpr fun s hs ht => Set.disjoint_left.mp hGap (hBand s hs) ht
    · cases tip
      · right
        intro s hs t ht hst
        rw [hY,hY]
        simp only [Bool.false_eq_true,if_false]
        linarith only [hst]
      · left
        intro s hs t ht hst
        rw [hY,hY]
        simp only [if_true]
        linarith only [hst]
    · intro v hv
      obtain ⟨_,hP,hRe,hIm,hDer⟩ := hInv v hv
      have hI : inv v∈Ioo l r := by
        cases tip
        · change c-hi < c-v ∧ c-v < c-lo
          exact ⟨by linarith only [hv.2],by linarith only [hv.1]⟩
        · change lo-c < v-c ∧ v-c < hi-c
          exact ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
      have hHeight : y (inv v)=v := (congrArg Complex.im hP).trans (cartPoint_im _ _)
      refine ⟨hI,hHeight,hP,?_,hIm,hDer⟩
      change 0=(A.tangent (inv v)).re/(A.tangent (inv v)).im
      rw [hRe,zero_div]
  · let rows : D8HeightBandArcRows A.closedSource lo hi :=
      { count := 0
        X := fun i => i.elim0
        X₁ := fun i => i.elim0
        X₂ := fun i => i.elim0
        jet := fun i => i.elim0
        point := fun i => i.elim0
        complete := by
          intro z hz hy
          exact (hActive ((hSame z.im hy).mp (hSource hz).2)).elim }
    refine ⟨rows,fun hh => (hActive hh).elim,fun _ => rfl,?_⟩
    intro i
    exact (show Fin 0 from i).elim0

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_ray_height_band_rows_with_fragments
