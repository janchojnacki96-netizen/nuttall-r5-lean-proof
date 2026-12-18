import Nuttall.DeficitIActualStoppedSquareCoordinatesSameNativeCover
import Nuttall.DeficitIActualStoppedHSquareBandReceiptsOfW

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation LensCommonCollar
open scoped Topology
noncomputable section

/-- A physical sorted edge lies on the carrier of its own exact
selected parent, not only somewhere in the augmented union. -/
theorem actual_stopped_square_label_point_on_own_carrier
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (E t).chart.tip (L t)
      (r t) (S t) (dlo t) (dhi t) (K t))
    (C₁ b : ℝ) (χ : ℝ→ℝ)
    {n : ℕ} (Y : Fin (n+2)→ℝ) (T : ℝ)
    (P : D8StoppedSquareBandCoordinates E M R Y T
      (⋃ j, d8AugmentedHeightParentCarrier E M R D C₁ b χ j))
    (bands : Set (ℝ×ℝ)) (band : Fin (n+1)≃bands)
    (hBand : ∀ i, (band i).1=(Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ p : D8AugmentedHeightParent E M R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier E M R D C₁ b χ p) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i)≃Sigma (fun p : D8AugmentedHeightParent E M R =>
      Fin (rows (band i) p).count))
    (hLabel : ∀ i e, P.label i e=(ord i e).1)
    (hX : ∀ i e t, P.X i e.castSucc.succ t=(rows (band i) (ord i e).1).X (ord i e).2 t) :
    ∀ i e t, t∈Ioo (Y i.castSucc) (Y i.succ) →
      cartPoint (P.X i e.castSucc.succ t) t∈d8AugmentedHeightParentCarrier E M R D C₁ b χ (P.label i e) := by
  intro i e t ht
  have hlo : (band i).1.1=Y i.castSucc := congrArg Prod.fst (hBand i)
  have hhi : (band i).1.2=Y i.succ := congrArg Prod.snd (hBand i)
  rw [hLabel i e,hX i e t]
  apply (rows (band i) (ord i e).1).point (ord i e).2 t
  rwa [hlo,hhi]

set_option maxHeartbeats 3700000 in
/-- The same dependent permutation that creates P and its native
hCover transports the genuine native fragment data to the same
P.X/P.X₁ row. No reordering of arcs or selection of a second
inverse branch occurs here. -/
theorem actual_stopped_square_native_fragments_on_same_P
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (E t).chart.tip (L t)
      (r t) (S t) (dlo t) (dhi t) (K t))
    (C₁ b : ℝ) (χ : ℝ→ℝ)
    {n : ℕ} (Y : Fin (n+2)→ℝ) (T : ℝ)
    (P : D8StoppedSquareBandCoordinates E M R Y T
      (⋃ j, d8AugmentedHeightParentCarrier E M R D C₁ b χ j))
    (bands : Set (ℝ×ℝ)) (band : Fin (n+1)≃bands)
    (hBand : ∀ i, (band i).1=(Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ p : D8AugmentedHeightParent E M R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier E M R D C₁ b χ p) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i)≃Sigma (fun p : D8AugmentedHeightParent E M R =>
      Fin (rows (band i) p).count))
    (hLabel : ∀ i e, P.label i e=(ord i e).1)
    (hX : ∀ i e t, P.X i e.castSucc.succ t=(rows (band i) (ord i e).1).X (ord i e).2 t ∧
      P.X₁ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₁ (ord i e).2 t)
    (l r₁ : ∀ e : bands, ∀ j : D8StoppedArcIndex E M R, Fin (rows e (Sum.inl j)).count→ℝ)
    (inv : ∀ e : bands, ∀ j : D8StoppedArcIndex E M R, Fin (rows e (Sum.inl j)).count→ℝ→ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    let α := fun (δ : ℝ) (i : Fin (n+1)) => Y i.castSucc+δ
    let β := fun (δ : ℝ) (i : Fin (n+1)) => Y i.succ-δ
    (∀ δ i e, (P.start δ i e,P.stop δ i e)=
      match ord i e with
      | ⟨Sum.inl j,s⟩ =>
        (min (inv (band i) j s ((band i).1.1+δ)) (inv (band i) j s ((band i).1.2-δ)),
         max (inv (band i) j s ((band i).1.1+δ)) (inv (band i) j s ((band i).1.2-δ)))
      | ⟨Sum.inr _,_⟩ => (0,0)) →
    (∀ e j f,
      (StrictMonoOn (y j) (Icc (l e j f) (r₁ e j f)) ∨ StrictAntiOn (y j) (Icc (l e j f) (r₁ e j f))) ∧
      (∀ s∈Ioo (l e j f) (r₁ e j f), HasDerivAt (A j).point ((A j).tangent s) s) ∧
      ContinuousOn (fun s => ((A j).tangent s).im) (Ioo (l e j f) (r₁ e j f)) ∧
      (∀ t∈Ioo e.1.1 e.1.2,
        inv e j f t∈Ioo (l e j f) (r₁ e j f) ∧ y j (inv e j f t)=t ∧
        (A j).point (inv e j f t)=cartPoint ((rows e (Sum.inl j)).X f t) t ∧
        (rows e (Sum.inl j)).X₁ f t=((A j).tangent (inv e j f t)).re/((A j).tangent (inv e j f t)).im ∧
        ((A j).tangent (inv e j f t)).im≠0) ∧
      (∀ t∈Ioo e.1.1 e.1.2, inv e j f t∈(A j).support)) →
    ∃ (lb ub : ∀ i : Fin (n+1), Fin (P.m i)→ℝ) (ii : ∀ i : Fin (n+1), Fin (P.m i)→ℝ→ℝ),
      (∀ δ i e j, P.label i e=Sum.inl j →
        P.start δ i e=min (ii i e (α δ i)) (ii i e (β δ i)) ∧
        P.stop δ i e=max (ii i e (α δ i)) (ii i e (β δ i))) ∧
      (∀ i e j, P.label i e=Sum.inl j →
        (StrictMonoOn (y j) (Icc (lb i e) (ub i e)) ∨ StrictAntiOn (y j) (Icc (lb i e) (ub i e))) ∧
        (∀ s∈Ioo (lb i e) (ub i e), HasDerivAt (A j).point ((A j).tangent s) s) ∧
        ContinuousOn (fun s => ((A j).tangent s).im) (Ioo (lb i e) (ub i e)) ∧
        (∀ t∈Ioo (Y i.castSucc) (Y i.succ),
          ii i e t∈Ioo (lb i e) (ub i e) ∧ y j (ii i e t)=t ∧
          (A j).point (ii i e t)=cartPoint (P.X i e.castSucc.succ t) t ∧
          P.X₁ i e.castSucc.succ t=((A j).tangent (ii i e t)).re/((A j).tangent (ii i e t)).im ∧
          ((A j).tangent (ii i e t)).im≠0) ∧
        (∀ t∈Ioo (Y i.castSucc) (Y i.succ), ii i e t∈(A j).support)) := by
  intro A y α β hEnds hFrag
  let lb (i : Fin (n+1)) (e : Fin (P.m i)) : ℝ :=
    match ord i e with
    | ⟨Sum.inl j,f⟩ => l (band i) j f
    | ⟨Sum.inr _,_⟩ => 0
  let ub (i : Fin (n+1)) (e : Fin (P.m i)) : ℝ :=
    match ord i e with
    | ⟨Sum.inl j,f⟩ => r₁ (band i) j f
    | ⟨Sum.inr _,_⟩ => 0
  let ii (i : Fin (n+1)) (e : Fin (P.m i)) : ℝ→ℝ :=
    match ord i e with
    | ⟨Sum.inl j,f⟩ => inv (band i) j f
    | ⟨Sum.inr _,_⟩ => 0
  have hLo (i : Fin (n+1)) : (band i).1.1=Y i.castSucc := congrArg Prod.fst (hBand i)
  have hHi (i : Fin (n+1)) : (band i).1.2=Y i.succ := congrArg Prod.snd (hBand i)
  have hOrd (i : Fin (n+1)) (e : Fin (P.m i)) (j : D8StoppedArcIndex E M R)
      (hj : P.label i e=Sum.inl j) :
      ∃ f : Fin (rows (band i) (Sum.inl j)).count, ord i e=⟨Sum.inl j,f⟩ := by
    have h := (hLabel i e).symm.trans hj
    rcases ht : ord i e with ⟨p,f⟩
    rw [ht] at h
    change p=Sum.inl j at h
    subst p
    exact ⟨f,by first | exact ht | rfl⟩
  refine ⟨lb,ub,ii,?_,?_⟩
  · intro δ i e j hj
    obtain ⟨f,hf⟩ := hOrd i e j hj
    have hz := hEnds δ i e
    simp only [hf,hLo,hHi] at hz
    constructor
    · simpa only [ii,hf,α,β] using congrArg Prod.fst hz
    · simpa only [ii,hf,α,β] using congrArg Prod.snd hz
  · intro i e j hj
    obtain ⟨f,hf⟩ := hOrd i e j hj
    obtain ⟨hMono,hJet,hVel,hInv,hSupp⟩ := hFrag (band i) j f
    have hTransfer (t : ℝ) (ht : t∈Ioo (Y i.castSucc) (Y i.succ)) :
        t∈Ioo (band i).1.1 (band i).1.2 := by
      rw [hLo i,hHi i]
      exact ht
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [lb,ub,hf] using hMono
    · simpa only [lb,ub,hf] using hJet
    · simpa only [lb,ub,hf] using hVel
    · intro t ht
      have hx := Eq.mp (congrArg (fun u : Sigma (fun p : D8AugmentedHeightParent E M R =>
          Fin (rows (band i) p).count) =>
        P.X i e.castSucc.succ t = (rows (band i) u.1).X u.2 t ∧
        P.X₁ i e.castSucc.succ t = (rows (band i) u.1).X₁ u.2 t) hf) (hX i e t)
      simpa only [ii,lb,ub,hf,hx.1,hx.2] using hInv t (hTransfer t ht)
    · intro t ht
      simpa only [ii,hf] using hSupp t (hTransfer t ht)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_square_native_fragments_on_same_P

#print axioms Nuttall.DeficitI.actual_stopped_square_label_point_on_own_carrier
