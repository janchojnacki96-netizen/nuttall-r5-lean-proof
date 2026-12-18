import Nuttall.DeficitIActualStoppedSquareNativeFragmentsOnSameP

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar
noncomputable section
set_option autoImplicit false

/-- An unmarked physical source point strictly between the two square
walls must be on its own native edge, and the same edge inverse
recovers its original arclength parameter. -/
theorem firstMode_square_native_point_recovers_own_edge_and_inverse
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    {F : Bool → ℂ → ℂ} {r S dl dh K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (F tip)
      (r tip) (S tip) (dl tip) (dh tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ → ℝ) (marks : Set ℝ)
    {n : ℕ} (Y : Fin (n+2) → ℝ) (T : ℝ)
    (P : D8StoppedSquareBandCoordinates E M R Y T
      (⋃ z, d8AugmentedHeightParentCarrier E M R D C₁ b χ z))
    (bands : Set (ℝ×ℝ)) (bandOf : Fin (n+1) ≃ bands)
    (hBand : ∀ i, (bandOf i).1 = (Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ z : D8AugmentedHeightParent E M R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier E M R D C₁ b χ z) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i) ≃ Sigma (fun z => Fin (rows (bandOf i) z).count))
    (hLabels : ∀ i e, P.label i e = (ord i e).1)
    (hCoords : ∀ i e t, P.X i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X (ord i e).2 t)
    (i : Fin (n+1))
    (j : D8StoppedArcIndex E M R)
    (inv : Fin (P.m i) → ℝ → ℝ) :
    let A := d10StoppedSource E M R j
    let C := d8AugmentedHeightParentCarrier E M R D C₁ b χ
    (∀ p q, p ≠ q → ∀ w ∈ C p ∩ C q, w.im ∈ marks) →
    (∀ e, P.label i e = Sum.inl j → ∀ t ∈ Ioo (Y i.castSucc) (Y i.succ),
      A.point (inv e t) = cartPoint (P.X i e.castSucc.succ t) t ∧ inv e t ∈ A.support) →
    ∀ s ∈ A.support, let z := A.point s
      z.im ∈ Ioo (Y i.castSucc) (Y i.succ) → z.im ∉ marks → z.re ∈ Ioo (-T) T →
      ∃ e, P.label i e = Sum.inl j ∧
        cartPoint (P.X i e.castSucc.succ z.im) z.im = z ∧ inv e z.im = s := by
  intro A C hContact hInv s hs z hy hReg hx
  have hc : z ∈ C (Sum.inl j) := subset_closure ⟨s,hs,rfl⟩
  obtain ⟨mid,hMid⟩ := P.fibres i z (mem_iUnion_of_mem (Sum.inl j) hc) hy
  have h0 : mid ≠ 0 := by
    intro he
    rw [he,P.first i z.im hy] at hMid
    exact (ne_of_gt hx.1) hMid
  have hLast : mid ≠ Fin.last (P.m i+1) := by
    intro he
    rw [he,P.last i z.im hy] at hMid
    exact (ne_of_lt hx.2) hMid
  have hm0 : mid.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hm1 : mid.val ≠ P.m i+1 := fun h => hLast (Fin.ext h)
  let e : Fin (P.m i) := ⟨mid.val-1,by
    have H := mid.isLt
    omega⟩
  have he : e.castSucc.succ = mid := Fin.ext (by
    change mid.val-1+1 = mid.val
    omega)
  have hz : cartPoint (P.X i e.castSucc.succ z.im) z.im = z := by
    apply Complex.ext
    · rw [cartPoint_re,he,←hMid]
    · exact cartPoint_im _ _
  have hr := actual_stopped_square_label_point_on_own_carrier E M R D C₁ b χ
    Y T P bands bandOf hBand rows ord hLabels hCoords i e z.im hy
  rw [hz] at hr
  have hLabel : P.label i e = Sum.inl j := by
    by_contra hn
    exact hReg (hContact _ _ hn z ⟨hr,hc⟩)
  obtain ⟨hp,hSupp⟩ := hInv e hLabel z.im hy
  have hInj := (d8StoppedArcParents E M R j.1).injective j.2
  exact ⟨e,hLabel,hz,hInj hSupp hs (hp.trans hz)⟩

end
end Nuttall.DeficitII
