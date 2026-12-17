import Nuttall.DeficitIIFirstModeMiddlePointNormalProbes
import Nuttall.DeficitIIFirstModeMiddleHeightInverseTrim
import Nuttall.DeficitIActualStoppedNativeHeightBandFamilyWithFragments

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar
noncomputable section
set_option autoImplicit false

/-- Select the actual native graph row in the sorted augmented atlas.
The retained physical fragment identifies its inverse with the
original arclength point. A smaller closed parameter neighborhood
stays inside the same open fragment and supplies the support guard. -/
theorem firstMode_native_middle_point_data_of_sorted_atlas
    (G : D10ActualStoppedContour)
    (right : Bool) (splice : Option Bool)
    (child : Fin (G.R right (Sum.inr splice)).cells.count)
    {g : ℝ → ℝ} {a b speed lo hi s : ℝ}
    (B : CauchyPhysicalGraphHeightBudget
      (G.R right (Sum.inr splice)).parentPoint g
      (G.R right (Sum.inr splice)).parentLength a b speed)
    {Dsrc : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip (Dsrc tip)
      G.Q.R G.Q.S (dlo tip) (dhi tip) G.Q.K)
    (bCut : ℝ) (χ : ℝ → ℝ) {levels : Set ℝ} {n : ℕ} :
    let src : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R src
    let y := (A.point s).im
    let T := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ bCut χ
    s∈Ioo 0 (G.R right (Sum.inr splice)).length →
    y∈Ioo lo hi →
    ∀ (rows : ∀ p : D8AugmentedHeightParent G.E G.N G.R, D8HeightBandArcRows (T p) lo hi)
      (ord : Fin n ≃ (Sigma fun p : D8AugmentedHeightParent G.E G.N G.R => Fin (rows p).count)),
      D8ActualNativeBandFragments A levels (rows (Sum.inl src)) →
      let X := fun j => (rows (ord j).1).X (ord j).2
      let X₁ := fun j => (rows (ord j).1).X₁ (ord j).2
      ∃ (j : Fin n) (l r : ℝ),
        (ord j).1 = Sum.inl src ∧
        (∀ t∈Ioo lo hi, cartPoint (X j t) t∈T ((ord j).1)) ∧
        Icc l r ⊆ A.support ∧ l < r ∧ s∈Ioo l r ∧
        A.point s=cartPoint (X j y) y ∧
        HasDerivAt A.point (A.tangent s) s ∧ (A.tangent s).im≠0 ∧
        (A.tangent s).re=X₁ j y*(A.tangent s).im ∧
        HasDerivAt (X j) (X₁ j y) y := by
  intro src A y T hs hy rows ord frag X X₁
  let Rm := G.R right (Sum.inr splice)
  have hc : CauchyNativeParentArcCell A Rm.parentPoint Rm.parentTangent
      Rm.parentLength (Rm.start child) Rm.curvature Rm.length := Rm.chart child
  have hsSupp : s∈A.support := hc.support.symm ▸ Ioo_subset_Icc_self hs
  have hz : A.point s∈A.closedSource := subset_closure ⟨s,hsSupp,rfl⟩
  let row := rows (Sum.inl src)
  obtain ⟨k,_,_⟩ := row.complete (A.point s) hz hy
  obtain ⟨l,r,inv,hSupp,_,_,_,_,_,hJet,_,hInv⟩ := frag k
  obtain ⟨ht,hY,hPt,hSlope,hVel,_⟩ := hInv y hy
  have hMono := native_height_child_strictMono B hc
  have he : inv y=s := hMono.injOn (hSupp ht) hsSupp hY
  rw [he] at ht hPt hSlope hVel
  let m : Sigma fun p : D8AugmentedHeightParent G.E G.N G.R => Fin (rows p).count :=
    ⟨Sum.inl src,k⟩
  let j := ord.symm m
  have hj : ord j=m := ord.apply_symm_apply m
  have hX : X j=row.X k := by
    change (rows (ord j).1).X (ord j).2 = row.X k
    rw [hj]
  have hX₁ : X₁ j=row.X₁ k := by
    change (rows (ord j).1).X₁ (ord j).2 = row.X₁ k
    rw [hj]
  let l' := (l+s)/2
  let r' := (s+r)/2
  have hl' : l < l' ∧ l' < s := by dsimp [l']; constructor <;> linarith only [ht.1]
  have hr' : s < r' ∧ r' < r := by dsimp [r']; constructor <;> linarith only [ht.2]
  have hsub : Icc l' r' ⊆ A.support :=
    fun _ hz => hSupp ⟨hl'.1.trans_le hz.1,hz.2.trans_lt hr'.2⟩
  refine ⟨j,l',r',congrArg Sigma.fst hj,?_,hsub,hl'.2.trans hr'.1,⟨hl'.2,hr'.1⟩,
    ?_,hJet s ht,hVel,?_,?_⟩
  · intro t hT
    exact (rows (ord j).1).point (ord j).2 t hT
  · rw [hX]
    exact hPt
  · rw [hX₁,hSlope,div_mul_cancel₀ _ hVel]
  · rw [hX,hX₁]
    exact (row.jet k y hy).1

end
end Nuttall.DeficitII
