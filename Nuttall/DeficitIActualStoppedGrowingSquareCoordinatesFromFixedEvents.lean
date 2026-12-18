import Nuttall.DeficitIActualStoppedSquareCoordinatesFromPhysicalEventRows
import Nuttall.DeficitIActualAugmentedSquareWallFrame

/-! Extend the actual coordinate/trim construction to every sufficiently
large symmetric frame using one fixed physical event set. Only the
two new frame heights move; their arclength fibres are handled by
the exact physical singleton-fibre theorem, not inferred from marks. -/
namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory Metric TruncatedDeformation CurvedRoot LensCommonCollar
open scoped Interval BigOperators Topology
noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4100000 in
theorem actual_stopped_growing_square_coordinates_from_fixed_events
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
    {a : ℝ} (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank = ((d8StoppedCollarCarrier E false bank ∪
      d8StoppedCollarCarrier E true bank) ∪ ⋃ j, (M bank j).closedSource))
    (hLipC : ∀ bank, IsCompact (Lip bank))
    (hχC : ContinuousOn χ (Icc (-b) b))
    (hTip : ∀ tip, (E tip).chart.tip.re=a) :
    let H : Set ℝ := marks₀
    let J := D8StoppedArcIndex E M R
    let Par := D8AugmentedHeightParent E M R
    let C := d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ
    let carrier := ⋃ p : Par, C p
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    (∀ p q : Par, p≠q → ∀ z∈C p∩C q, z.im∈H) →
    (-b∈H ∧ b∈H) →
    (∀ tip, ((E tip).outRay 0).im∈H) →
    (∀ tip, (E tip).chart.tip.im-(E tip).ρ∈H ∧ (E tip).chart.tip.im+(E tip).ρ∈H) →
    (∀ tip, let E₀ := E tip
      (if tip then E₀.chart.tip.im else E₀.chart.tip.im-E₀.ρ)∈H ∧
      (if tip then E₀.chart.tip.im+E₀.ρ else E₀.chart.tip.im)∈H) →
    (∀ j, y j 0∈H ∧ y j (d8StoppedNativeHeightEndpoint E M R j)∈H) →
    (∀ (v : ℝ) j, ((A j).support ∩ y j ⁻¹' ({v} : Set ℝ)).Finite) →
    (∀ j s, s∈(A j).support → ((A j).tangent s).im=0 → y j s∈H) →
    (∀ tip k,
      let u := actualInternalAiryDirection (actualAuxAiryDirection k)
      let P := fun t : ℝ => (D tip).Z (u*(t:ℂ))
      let g := fun t : ℝ => (P t).im
      let e := exit tip k
      e∈Ioo 0 (Q.C₁*(E tip).ρ) ∧
      d8InternalAiryUnitAxis (D tip) u Q.C₁ (E tip).ρ = P '' Icc 0 e ∧
      g 0∈H ∧ g e∈H ∧ (∀ t∈Icc 0 e, deriv g t = 0 → g t∈H)) →
    ∀ᶠ T : ℝ in atTop, ∀ {n : ℕ} (Y : Fin (n+2) → ℝ),
    Y 0= -T → Y (Fin.last (n+1))=T → StrictMono Y →
    Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ) →
    let marks := insert (-T) (insert T marks₀)
    let B := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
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
  intro H J Par C carrier A y hContacts hK hRay hExtrema hShort hEnds hFib hStat hAxis
  have hDir (tip : Bool) : (E tip).o.re=0 := by
    rw [hOut tip]
    cases tip <;> simp
  have hFr := actual_augmented_height_carrier_eventually_inside_square_walls
    E M R D Q.C₁ Lip hLip hLipC hχC hDir hTip (0:ℂ)
  filter_upwards [eventually_gt_atTop (0:ℝ),hFr] with T hT hFrame
  intro n Y hBot hTop hY hRange
  have hGap (i : Fin (n+1)) :
      Disjoint (Ioo (Y i.castSucc) (Y i.succ)) (Set.range Y) := by
    apply Set.disjoint_left.mpr
    rintro _ ht ⟨j,rfl⟩
    have hlo : i.castSucc < j := hY.lt_iff_lt.mp ht.1
    have hhi : j < i.succ := hY.lt_iff_lt.mp ht.2
    change i.val < j.val at hlo
    change j.val < i.val+1 at hhi
    omega
  have hFin (j : J) : ((A j).support ∩ y j ⁻¹' (Set.range Y)).Finite := by
    have hf : (Set.range Y).Finite := finite_range _
    apply (hf.biUnion (fun v _ => hFib v j)).subset
    intro s hs
    exact mem_iUnion₂.mpr ⟨y j s,hs.2,hs.1,rfl⟩
  have hFixed := actual_stopped_square_coordinates_from_physical_event_rows E Q M R D DC
    hb χ χ₁ χ₂ hχ marks₀ exit hOut hZ hR hCut hSeed hT Y hY hBot hTop hRange
    hGap hContacts hFrame.2.2 hK hRay hExtrema hShort hEnds hFin hStat hAxis
  intro marks B
  obtain ⟨band,hBand,rows,l,r,inv,hFrag,P,ord,hLabel,hX,hTrim,hCover⟩ := hFixed
  refine ⟨band,hBand,rows,l,r,inv,?_,P,ord,hLabel,hX,?_,?_⟩
  · intro e j f
    obtain ⟨hMono,hJet,hVel,hInv,hSupp⟩ := hFrag e j f
    refine ⟨hMono,?_,hVel,hInv,hSupp⟩
    intro s hs
    exact hJet s hs
  · intro δ i e
    cases hOrd : ord i e with
    | mk p k =>
      cases p <;> simpa only [hOrd] using hTrim δ i e
  · intro circle kind Hminus Δ pole k G hInt
    exact hCover circle kind Hminus Δ pole k (fun j => hInt j)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_growing_square_coordinates_from_fixed_events
