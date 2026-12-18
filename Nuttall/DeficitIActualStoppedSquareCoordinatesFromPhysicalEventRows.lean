import Nuttall.DeficitIActualStoppedNativeBandFamilyFromLiteralEventMarks
import Nuttall.DeficitIActualAugmentedPhysicalBandRows
import Nuttall.DeficitIActualStoppedSquareCoordinatesSameNativeCover

/-! Select one physical graph family and one native inverse tuple per
band, then form the literal P and native hCover from exactly those
tuples. The frame heights are the only moving calendar marks. This
does not assert the analytically distinct bank or cap identities. -/
namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory Metric TruncatedDeformation CurvedRoot LensCommonCollar
open scoped Interval BigOperators Topology
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6200000 in
theorem actual_stopped_square_coordinates_from_physical_event_rows
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L F F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi σ : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (DC : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (σ tip))
    {b : ℝ} (hb : 0<b) (χ χ₁ χ₂ : ℝ → ℝ)
    (hχ : ∀ y∈Ioo (-b) b, HasDerivAt χ (χ₁ y) y ∧ HasDerivAt χ₁ (χ₂ y) y)
    (marks₀ : Finset ℝ) (exit : Bool → Option Bool → ℝ)
    (hOut : ∀ tip : Bool, (E tip).o=if tip then I else -I)
    (hZ : ∀ tip, (E tip).chart.Z=(D tip).Z) (hR : ∀ tip, (E tip).chart.R=Q.S)
    (hCut : ∀ tip, Q.C₁*(E tip).ρ<Q.S)
    (hSeed : ∀ (tip k : Bool), ∃ t : ℝ,
      t∈Ioo (-(E tip).chart.R) (E tip).chart.R ∧ ((E tip).chart.velocity k t).im≠0)
    {T : ℝ} (hT : 0<T) {n : ℕ} (Y : Fin (n+2) → ℝ) (hY : StrictMono Y)
    (hBot : Y 0= -T) (hTop : Y (Fin.last (n+1))=T)
    (hRange : Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ))
    (hGap : ∀ i : Fin (n+1), Disjoint (Ioo (Y i.castSucc) (Y i.succ)) (Set.range Y)) :
    let marks := insert (-T) (insert T marks₀)
    let H : Set ℝ := marks₀
    let J := D8StoppedArcIndex E M R
    let Par := D8AugmentedHeightParent E M R
    let C := d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ
    let carrier := ⋃ p : Par, C p
    let B := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    (∀ p q : Par, p≠q → ∀ z∈C p∩C q, z.im∈H) →
    (∀ z∈carrier, -T<z.re ∧ z.re<T) →
    (-b∈H ∧ b∈H) →
    (∀ tip, ((E tip).outRay 0).im∈H) →
    (∀ tip, (E tip).chart.tip.im-(E tip).ρ∈H ∧ (E tip).chart.tip.im+(E tip).ρ∈H) →
    (∀ tip, let E₀ := E tip
      (if tip then E₀.chart.tip.im else E₀.chart.tip.im-E₀.ρ)∈H ∧
      (if tip then E₀.chart.tip.im+E₀.ρ else E₀.chart.tip.im)∈H) →
    (∀ j, y j 0∈H ∧ y j (d8StoppedNativeHeightEndpoint E M R j)∈H) →
    (∀ j, ((A j).support ∩ y j ⁻¹' (Set.range Y)).Finite) →
    (∀ j s, s∈(A j).support → ((A j).tangent s).im=0 → y j s∈H) →
    (∀ tip k,
      let u := actualInternalAiryDirection (actualAuxAiryDirection k)
      let P := fun t : ℝ => (D tip).Z (u*(t:ℂ))
      let g := fun t : ℝ => (P t).im
      let e := exit tip k
      e∈Ioo 0 (Q.C₁*(E tip).ρ) ∧
      d8InternalAiryUnitAxis (D tip) u Q.C₁ (E tip).ρ = P '' Icc 0 e ∧
      g 0∈H ∧ g e∈H ∧ (∀ t∈Icc 0 e, deriv g t = 0 → g t∈H)) →
    ∃ band : Fin (n+1) ≃ B, (∀ i, (band i).1=(Y i.castSucc,Y i.succ)) ∧
    ∃ rows : ∀ e : B, ∀ p : Par, D8HeightBandArcRows (C p) e.1.1 e.1.2,
    ∃ l r : ∀ e : B, ∀ j : J, Fin (rows e (Sum.inl j)).count → ℝ,
    ∃ inv : ∀ e : B, ∀ j : J, Fin (rows e (Sum.inl j)).count → ℝ → ℝ,
      (∀ e j f,
        (StrictMonoOn (y j) (Icc (l e j f) (r e j f)) ∨ StrictAntiOn (y j) (Icc (l e j f) (r e j f))) ∧
        (∀ s∈Ioo (l e j f) (r e j f), HasDerivAt (A j).point ((A j).tangent s) s) ∧
        ContinuousOn (fun s => ((A j).tangent s).im) (Ioo (l e j f) (r e j f)) ∧
        (∀ t∈Ioo e.1.1 e.1.2,
          inv e j f t∈Ioo (l e j f) (r e j f) ∧ y j (inv e j f t)=t ∧
          (A j).point (inv e j f t)=cartPoint ((rows e (Sum.inl j)).X f t) t ∧
          (rows e (Sum.inl j)).X₁ f t=((A j).tangent (inv e j f t)).re/((A j).tangent (inv e j f t)).im ∧
          ((A j).tangent (inv e j f t)).im≠0) ∧
        (∀ t∈Ioo e.1.1 e.1.2, inv e j f t∈(A j).support)) ∧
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
  intro marks H J Par C carrier B A y hContacts hWalls hK hRay hExtrema hShort hEnds hFin hStat hAxis
  classical
  obtain ⟨band,hBand⟩ := actual_fixed_square_height_gap_equiv_frame_marks marks₀ Y hY hBot hTop hRange
  let H' := Set.range Y
  have hH' : H'.Finite := finite_range _
  have hIncl : H⊆H' := by
    intro x hx
    change x∈Set.range Y
    rw [hRange]
    exact Or.inr hx
  have hOne (e : B) :
      ∃ rows : ∀ p : Par, D8HeightBandArcRows (C p) e.1.1 e.1.2,
        ∀ j : J, D8ActualNativeBandFragments (A j) H' (rows (Sum.inl j)) := by
    let i := band.symm e
    have he : e.1=(Y i.castSucc,Y i.succ) := by
      have hh := hBand i
      rw [band.apply_symm_apply e] at hh
      exact hh
    have hlo : e.1.1=Y i.castSucc := congrArg Prod.fst he
    have hhi : e.1.2=Y i.succ := congrArg Prod.snd he
    have hG : Disjoint (Ioo e.1.1 e.1.2) H' := by
      rw [hlo,hhi]
      exact hGap i
    have hFlo : e.1.1∈H' := hlo.symm ▸ mem_range_self i.castSucc
    have hFhi : e.1.2∈H' := hhi.symm ▸ mem_range_self i.succ
    have hLt : e.1.1 < e.1.2 := by
      rw [hlo,hhi]
      apply hY
      change i.val < i.val+1
      omega
    let mid := (e.1.1+e.1.2)/2
    have hmid : mid∈Ioo e.1.1 e.1.2 := ⟨by dsimp [mid]; linarith only [hLt],
      by dsimp [mid]; linarith only [hLt]⟩
    obtain ⟨N,hN⟩ := actual_stopped_native_height_band_family_from_literal_event_marks E M R
      hmid hH' hG hFlo hFhi hOut (fun tip => hIncl (hRay tip))
      (fun tip => ⟨hIncl (hExtrema tip).1,hIncl (hExtrema tip).2⟩)
      (fun j => ⟨hIncl (hEnds j).1,hIncl (hEnds j).2⟩)
      hFin (fun j s hs hz => hIncl (hStat j s hs hz))
    have hAux (p : Option (Bool ⊕ (Bool × Option Bool))) :
        Nonempty (D8HeightBandArcRows (C (Sum.inr p)) e.1.1 e.1.2) := by
      rcases p with _|p
      · exact actual_old_cut_band_rows hb hmid hG (hIncl hK.1) (hIncl hK.2) hχ
      · rcases p with tip|⟨tip,k⟩
        · exact actual_short_original_vertical_band_rows E tip (hOut tip) hmid hG
            (hIncl (hShort tip).1) (hIncl (hShort tip).2)
        · obtain ⟨hExit,hImage,hFirst,hLast,hCrit⟩ := hAxis tip k
          exact actual_internalAiry_active_heightBand_rows (E tip) Q (D tip) (DC tip)
            (hZ tip) (hR tip) (hCut tip) (hSeed tip) (actualAuxAiryDirection k)
            hExit hH' hmid hG hImage (hIncl hFirst) (hIncl hLast)
            (fun t ht hz => hIncl (hCrit t ht hz))
    let rows : ∀ p : Par, D8HeightBandArcRows (C p) e.1.1 e.1.2 := fun p =>
      match p with
      | Sum.inl j => N j
      | Sum.inr u => Classical.choice (hAux u)
    exact ⟨rows,hN⟩
  choose rows hRows using hOne
  have hh (e : B) (j : J) (f : Fin (rows e (Sum.inl j)).count) := hRows e j f
  choose l r inv hFrag using hh
  have hInv (e : B) (j : J) (f : Fin (rows e (Sum.inl j)).count) (v : ℝ)
      (hv : v∈Ioo e.1.1 e.1.2) :
      inv e j f v∈(A j).support ∧ (A j).point (inv e j f v)=cartPoint ((rows e (Sum.inl j)).X f v) v := by
    obtain ⟨hSupport,_,_,_,_,_,_,_,hV⟩ := hFrag e j f
    obtain ⟨hIn,_,hP,_⟩ := hV v hv
    exact ⟨hSupport hIn,hP⟩
  have hMono (e : B) (j : J) (f : Fin (rows e (Sum.inl j)).count) :
      ∃ l₀ r₀ : ℝ, (StrictMonoOn (y j) (Icc l₀ r₀) ∨ StrictAntiOn (y j) (Icc l₀ r₀)) ∧
        ∀ v∈Ioo e.1.1 e.1.2, inv e j f v∈Icc l₀ r₀ := by
    obtain ⟨_,_,_,_,_,hM,_,_,hV⟩ := hFrag e j f
    exact ⟨l e j f,r e j f,hM,fun v hv => Ioo_subset_Icc_self (hV v hv).1⟩
  obtain ⟨P,ord,hLab,hX,hTrim,hCover⟩ := actual_stopped_square_coordinates_with_same_native_cover
    E M R D Q.C₁ b χ marks₀ hT Y hY hRange hGap hContacts hWalls band hBand rows inv hInv hMono
  refine ⟨band,hBand,rows,l,r,inv,?_,P,ord,hLab,hX,hTrim,hCover⟩
  intro e j f
  obtain ⟨hS,_,_,_,_,hM,hJet,hVel,hV⟩ := hFrag e j f
  refine ⟨hM,hJet,hVel,?_,?_⟩
  · intro v hv
    obtain ⟨hIn,hY',hP,hX',hNz,_⟩ := hV v hv
    exact ⟨hIn,hY',hP,hX',hNz⟩
  · intro v hv
    exact hS (hV v hv).1

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_square_coordinates_from_physical_event_rows
