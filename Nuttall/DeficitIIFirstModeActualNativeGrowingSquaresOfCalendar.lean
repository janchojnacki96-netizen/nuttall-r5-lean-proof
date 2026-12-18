import Nuttall.DeficitIIFirstModeGrowingSquaresFromFiniteHeights
import Nuttall.DeficitID10ActualNativeLipCompactRightBound

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open RightStripBoundary LensEndpointActualLift LensHorizontalOverlap
open scoped Interval BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

/-- The actual growing square coordinates use the frame and lips of
the same physical realization. The local geometry is supplied by the
realization; calendar input for intersections and axis events stays explicit. -/
theorem firstMode_actual_native_growing_squares_of_calendar
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J₀ : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hb : 0 < p 1) (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hDepth : Q.V*Q.S ≤ p 1)
    (hCut : Q.C₁*ρ < Q.S)
    (hSeed : ∀ tip k : Bool, ∃ t : ℝ,
      t∈Ioo (-(J₀.contour.E tip).chart.R) (J₀.contour.E tip).chart.R ∧
        ((J₀.contour.E tip).chart.velocity k t).im≠0)
    (marks₀ : Finset ℝ) (exit : Bool → Option Bool → ℝ)
    (χ₁ χ₂ : ℝ → ℝ)
    (hχ : ∀ y∈Ioo (-(p 1)) (p 1),
      HasDerivAt (supportCut p X) (χ₁ y) y ∧ HasDerivAt χ₁ (χ₂ y) y)
    (hχC : ContinuousOn (supportCut p X) (Icc (-(p 1)) (p 1))) :
    let E := J₀.contour.E
    let M := J₀.contour.N
    let R := J₀.contour.R
    let D := fun tip => (J₀.frame tip).D
    let b := p 1
    let χ := supportCut p X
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
    (∀ j, y j 0∈H ∧ y j (d8StoppedNativeHeightEndpoint E M R j)∈H) →
    (∀ (levels : Set ℝ), levels.Finite → ∀ j, ((A j).support ∩ y j ⁻¹' levels).Finite) →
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
  intro E M R D b χ H J Par C carrier A y hContact hK hRay hExt hEnds hFib hStat hAxis
  have hRe (tip : Bool) : (E tip).chart.tip.re=p 0 := by
    change (J₀.frame tip).E.chart.tip.re = p 0
    have hh := congrArg Complex.re (J₀.frame tip).center
    cases tip <;> simpa [d8CircleCenter, cauchyD8CircleCenter] using hh
  have hUp : (E true).chart.tip.im = b := congrArg Complex.im (J₀.frame true).center
  have hDn : (E false).chart.tip.im = -b := congrArg Complex.im (J₀.frame false).center
  have hShort (tip : Bool) : let E₀ := E tip
      (if tip then E₀.chart.tip.im else E₀.chart.tip.im-E₀.ρ)∈H ∧
      (if tip then E₀.chart.tip.im+E₀.ρ else E₀.chart.tip.im)∈H := by
    cases tip
    · exact ⟨(hExt false).1,hDn.symm ▸ hK.1⟩
    · exact ⟨hUp.symm ▸ hK.2,(hExt true).2⟩
  have hCut' (tip : Bool) : Q.C₁*(E tip).ρ<Q.S := by
    rw [show (E tip).ρ=ρ from (J₀.frame tip).radius]
    exact hCut
  have hComp : ∀ bank, IsCompact (J₀.contour.Lip bank) :=
    (J₀.lip_isCompact_and_common_right_bound hρ hSmall hDepth).1
  have hAll := firstMode_stopped_growing_squares_from_finite_heights E Q M R D (fun tip => (J₀.frame tip).C)
    hb χ χ₁ χ₂ hχ marks₀ exit (fun tip => (J₀.frame tip).orientation)
    (fun tip => (J₀.frame tip).Z_eq) (fun tip => (J₀.frame tip).modelRadius)
    hCut' hSeed J₀.contour.Lip J₀.lip_eq hComp hχC hRe
    hContact hK hRay hExt hShort hEnds hFib hStat hAxis
  filter_upwards [hAll] with T hT
  intro n Y hBot hTop hSort hRange
  obtain ⟨band, hBand, rows, l, r, inv, hFrag, P, ord, hLabel, hX, hTrim, hCover⟩ :=
    hT (n:=n) Y hBot hTop hSort hRange
  refine ⟨band,hBand,rows,l,r,inv,?_,P,ord,hLabel,hX,?_,?_⟩
  · intro e j f
    exact hFrag e j f
  · intro δ i e
    cases he : ord i e with
    | mk parent j =>
      cases parent <;> simpa only [he] using hTrim δ i e
  · intro circle kind Hminus Δ pole k G hInt
    exact hCover circle kind Hminus Δ pole k (fun j => hInt j)

end
end Nuttall.DeficitII
