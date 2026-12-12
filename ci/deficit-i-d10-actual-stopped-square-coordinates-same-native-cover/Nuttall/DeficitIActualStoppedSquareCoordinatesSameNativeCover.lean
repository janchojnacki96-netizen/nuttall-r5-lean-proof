import Nuttall.DeficitIActualStoppedHGrowingPhysicalHeightAtlases
import Nuttall.DeficitIActualAugmentedSortedBandWithSquareWalls
import Nuttall.DeficitIActualFixedSquareNativeHCover

/-! Keep one dependent row permutation across the actual fixed walls,
native trim, and the later bank/edge hypotheses. Geometry is chosen
before the Cauchy density and evaluation point. -/
namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation
open scoped Interval BigOperators Topology
noncomputable section
set_option autoImplicit false

/-- The first, purely native reassembly field of
`D8StoppedSquareBandReceipts`, with no bank/edge premise. -/
def D8StoppedSquareBandNativeCover
    {E : Bool → CauchyLensEndpointAssemblyData}
    {M : Bool → D8StoppedLipParent → CauchyAnalyticSource} {R : D8StoppedArcRefinement M}
    {n : ℕ} {Y : Fin (n+2) → ℝ} {T : ℝ} {carrier : Set ℂ}
    (P : D8StoppedSquareBandCoordinates E M R Y T carrier)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (pole : ℂ) (k : Fin 2) : Prop :=
  let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
  let y := fun j s => ((A j).point s).im
  let G := fun j s =>
    (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
      ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
  let trim := fun j δ => ((A j).support ∩ {s : ℝ | ∀ v∈Set.range Y, δ≤|y j s-v|}) ∩ {s : ℝ | |y j s|≤T}
  let localNative := fun (δ : ℝ) (i : Fin (n+1)) (j : Fin (P.m i)) =>
    match P.label i j with
    | Sum.inl l => ∫ s in P.start δ i j..P.stop δ i j, G l s
    | Sum.inr _ => 0
  let Native := fun (δ : ℝ) (i : Fin (n+1)) => ∑ j : Fin (P.m i), localNative δ i j
  ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∑ i, Native δ i = ∑ j, ∫ s in trim j δ, G j s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4700000 in
theorem actual_stopped_square_coordinates_with_same_native_cover
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {Lchart : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (Lchart tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ → ℝ)
    (marks₀ : Finset ℝ) {T : ℝ} (hT : 0<T) {n : ℕ}
    (Y : Fin (n+2) → ℝ) (hY : StrictMono Y)
    (hRange : Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ))
    (hGap : ∀ i : Fin (n+1), Disjoint (Ioo (Y i.castSucc) (Y i.succ)) (Set.range Y)) :
    let marks := insert (-T) (insert T marks₀)
    let J := D8StoppedArcIndex E M R
    let Par := D8AugmentedHeightParent E M R
    let C := d8AugmentedHeightParentCarrier E M R D C₁ b χ
    let carrier := ⋃ p : Par, C p
    let B := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    (∀ p q : Par, p≠q → ∀ z∈C p∩C q, z.im∈(marks₀ : Set ℝ)) →
    (∀ z∈carrier, -T<z.re ∧ z.re<T) →
    ∀ (band : Fin (n+1) ≃ B) (_ : ∀ i, (band i).1=(Y i.castSucc,Y i.succ))
      (rows : ∀ e : B, ∀ p : Par, D8HeightBandArcRows (C p) e.1.1 e.1.2)
      (inv : ∀ e : B, ∀ j : J, Fin (rows e (Sum.inl j)).count → ℝ → ℝ),
    (∀ e j i v, v∈Ioo e.1.1 e.1.2 →
      inv e j i v∈(A j).support ∧
      (A j).point (inv e j i v)=cartPoint ((rows e (Sum.inl j)).X i v) v) →
    (∀ e j i, ∃ l r : ℝ, (StrictMonoOn (y j) (Icc l r) ∨ StrictAntiOn (y j) (Icc l r)) ∧
      ∀ v∈Ioo e.1.1 e.1.2, inv e j i v ∈ Icc l r) →
    ∃ P : D8StoppedSquareBandCoordinates E M R (n:=n) Y T carrier,
    ∃ ord : ∀ i, Fin (P.m i) ≃ Sigma (fun p : Par => Fin (rows (band i) p).count),
      (∀ i e, P.label i e=(ord i e).1) ∧
      (∀ i e t,
        P.X i e.castSucc.succ t=(rows (band i) (ord i e).1).X (ord i e).2 t ∧
        P.X₁ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₁ (ord i e).2 t ∧
        P.X₂ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₂ (ord i e).2 t) ∧
      (∀ δ i e, (P.start δ i e,P.stop δ i e) =
        match ord i e with
        | ⟨Sum.inl j,s⟩ =>
          (min (inv (band i) j s ((band i).1.1+δ)) (inv (band i) j s ((band i).1.2-δ)),
           max (inv (band i) j s ((band i).1.1+δ)) (inv (band i) j s ((band i).1.2-δ)))
        | ⟨Sum.inr _,_⟩ => (0,0)) ∧
      ∀ (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
        (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
        (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) (pole : ℂ) (k : Fin 2),
        let G := fun j s =>
          (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
            ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
        (∀ j, IntegrableOn (G j) (A j).support volume) →
        D8StoppedSquareBandNativeCover (n:=n) P circle kind Hminus Δ pole k := by
  intro marks J Par C carrier B A y hContact hWalls band hBand rows inv hInv hMono
  classical
  have hLo (i : Fin (n+1)) : (band i).1.1=Y i.castSucc := congrArg Prod.fst (hBand i)
  have hHi (i : Fin (n+1)) : (band i).1.2=Y i.succ := congrArg Prod.snd (hBand i)
  have hTransfer (i : Fin (n+1)) {t : ℝ} :
      t∈Ioo (Y i.castSucc) (Y i.succ) ↔ t∈Ioo (band i).1.1 (band i).1.2 := by
    rw [hLo i,hHi i]
  have hAnchor (i : Fin (n+1)) :
      ((band i).1.1+(band i).1.2)/2∈Ioo (band i).1.1 (band i).1.2 := by
    have hIdx : i.castSucc < i.succ := by
      change i.val < i.val+1
      omega
    have hLt : (band i).1.1 < (band i).1.2 := by rw [hLo i,hHi i]; exact hY hIdx
    exact ⟨by linarith only [hLt],by linarith only [hLt]⟩
  have hNo (i : Fin (n+1)) : Disjoint (Ioo (band i).1.1 (band i).1.2) (marks₀ : Set ℝ) := by
    apply Set.disjoint_left.mpr
    intro t ht hm
    apply Set.disjoint_left.mp (hGap i) ((hTransfer i).mpr ht)
    rw [hRange]
    exact Or.inr hm
  have hEach (i : Fin (n+1)) :=
    actual_augmented_sorted_height_band_attach_square_frame E M R D C₁ b χ T hT
      (hAnchor i) (hNo i) hContact hWalls (rows (band i))
  choose m ord hf using hEach
  let X (i : Fin (n+1)) : Fin (m i+2) → ℝ → ℝ :=
    Fin.cons (fun _ : ℝ => -T)
      (Fin.snoc (fun j : Fin (m i) => (rows (band i) (ord i j).1).X (ord i j).2) (fun _ : ℝ => T))
  let X₁ (i : Fin (n+1)) : Fin (m i+2) → ℝ → ℝ :=
    Fin.cons (fun _ : ℝ => (0:ℝ))
      (Fin.snoc (fun j : Fin (m i) => (rows (band i) (ord i j).1).X₁ (ord i j).2) (fun _ : ℝ => (0:ℝ)))
  let X₂ (i : Fin (n+1)) : Fin (m i+2) → ℝ → ℝ :=
    Fin.cons (fun _ : ℝ => (0:ℝ))
      (Fin.snoc (fun j : Fin (m i) => (rows (band i) (ord i j).1).X₂ (ord i j).2) (fun _ : ℝ => (0:ℝ)))
  let start (δ : ℝ) (i : Fin (n+1)) (e : Fin (m i)) : ℝ :=
    match ord i e with
    | ⟨Sum.inl j,s⟩ =>
      min (inv (band i) j s ((band i).1.1+δ)) (inv (band i) j s ((band i).1.2-δ))
    | ⟨Sum.inr _,_⟩ => 0
  let stop (δ : ℝ) (i : Fin (n+1)) (e : Fin (m i)) : ℝ :=
    match ord i e with
    | ⟨Sum.inl j,s⟩ =>
      max (inv (band i) j s ((band i).1.1+δ)) (inv (band i) j s ((band i).1.2-δ))
    | ⟨Sum.inr _,_⟩ => 0
  let P : D8StoppedSquareBandCoordinates E M R (n:=n) Y T carrier :=
    { m := m
      X := X
      X₁ := X₁
      X₂ := X₂
      label := fun i e => (ord i e).1
      start := start
      stop := stop
      first := fun i t _ => ((hf i).1 t).1
      last := fun i t _ => ((hf i).1 t).2
      strict := fun i t ht => (hf i).2.2.1 t ((hTransfer i).mp ht)
      jets := fun i e t ht => (hf i).2.1 e t ((hTransfer i).mp ht)
      edgeSet := by
        intro i e t ht he hEnd
        obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero he
        rcases Fin.eq_castSucc_or_eq_last j with ⟨f,rfl⟩|rfl
        · exact mem_iUnion_of_mem (ord i f).1 ((hf i).2.2.2.1 f t ((hTransfer i).mp ht))
        · exact (hEnd (Fin.ext rfl)).elim
      fibres := fun i w hw ht => (hf i).2.2.2.2 w hw ((hTransfer i).mp ht) }
  refine ⟨P,ord,fun _ _ => rfl,?_,?_,?_⟩
  · intro i e t
    exact ⟨by simp only [P,X,Fin.cons_succ,Fin.snoc_castSucc],
      by simp only [P,X₁,Fin.cons_succ,Fin.snoc_castSucc],
      by simp only [P,X₂,Fin.cons_succ,Fin.snoc_castSucc]⟩
  · intro δ i e
    cases he : ord i e with
    | mk p s =>
      cases p <;> simp only [P,start,stop,he]
  · intro circle kind Hminus Δ pole k G hInt
    exact actual_fixed_square_native_hCover_of_same_rows E M R D C₁ b χ
      circle kind Hminus Δ pole k marks₀ Y hRange band rows m ord inv hInv hMono hInt

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_square_coordinates_with_same_native_cover
