import Nuttall.DeficitIIFirstModeUpperRightCircleBanks
import Nuttall.DeficitIIFirstModeUpperLeftCircleBanks
import Nuttall.DeficitIActualStoppedSquareNativeFragmentsOnSameP

namespace Nuttall.DeficitII
open Complex Set Filter Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LowerEndpointGraph LensHorizontalOverlap SzegoLocalTubeBound OuterReflection Airy Airy.Saddle
open scoped Topology Matrix BigOperators ComplexConjugate
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 3200000 in
/-- Use the literal right upper circle banks on the same
native square edge and inherit both excluded extremal heights. -/
theorem firstMode_actual_square_upper_right_circle_ordinary
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (C : Chart G.Q (G.E true).chart.tip
      (G.F true) F₁ F₂
      (G.E true).chart.Z Z₁ 1)
    (hρ : 0<ε^8)
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hρR : ε^8<G.Q.R)
    (hWidth : ε^8<d8AxisFixedWidth G.Q)
    (hLower :
      (G.E false).chart.tip.im≤
        ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper :
      ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im≤
        (G.E true).chart.tip.im)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (hSeparate : 2*ε^8<
      ‖(G.E true).chart.tip-
        (G.E false).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (arc : Fin 24)
    (hParent :
      src.1=Sum.inl (true,Sum.inl arc))
    {L₀ : Bool→ℂ→ℂ} {r₀ S₀ dl₀ dh₀ K₀ : Bool→ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (G.E t).chart.tip (L₀ t)
      (r₀ t) (S₀ t) (dl₀ t) (dh₀ t) (K₀ t))
    {n : ℕ} (Y : Fin (n+2) → ℝ) (T : ℝ)
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T
      (⋃ j, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j))
    (bands : Set (ℝ×ℝ)) (bandOf : Fin (n+1) ≃ bands)
    (hBand : ∀ i, (bandOf i).1 = (Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ j : D8AugmentedHeightParent G.E G.N G.R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i) ≃ Sigma (fun j => Fin (rows (bandOf i) j).count))
    (hLabels : ∀ i e, P.label i e = (ord i e).1)
    (hCoords : ∀ i e t, P.X i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X (ord i e).2 t)
    (band : Fin (n+1)) (edge : Fin (P.m band))
    (hLabel : P.label band edge = Sum.inl src)
    (hSort : StrictMono Y)
    (marks : Finset ℝ) (hCalendar : Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ))
    (hExt : (G.E true).chart.tip.im-(G.E true).ρ∈marks ∧
      (G.E true).chart.tip.im+(G.E true).ρ∈marks)
    {w : ℂ}
    (hwY : w.im∈Ioo (Y band.castSucc) (Y band.succ))
    (hX : ContinuousAt (P.X band edge.castSucc.succ) w.im)
    (hAt : w.re=(P.X band edge.castSucc.succ) w.im)
    (hRight : (G.E true).chart.tip.re<w.re)
    (hCut : w∉curvedCut b χ) :

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    let S := fun z =>
      firstModeLensRow
        (endpointCircleLensRegion true (G.F true z))
        q p a b u h R lam d ε χ c ell z

    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PU z)⁻¹)

    let Hout := fun z =>
      WithLp.toLp 2
        (S z ᵥ* firstModeOuterModelInv a b d χ z)

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    ContinuousAt S w →

    ContinuousAt PU w →

    IsUnit (PU w) →

    Tendsto H
      (𝓝[{z : ℂ | z.re<(P.X band edge.castSucc.succ) z.im}] w)
      (𝓝 ((Hin w).ofLp)) ∧

    Tendsto H
      (𝓝[{z : ℂ | (P.X band edge.castSucc.succ) z.im<z.re}] w)
      (𝓝 ((Hout w).ofLp)) ∧

    (∀ reverse : Bool,

      let Δ := firstModeStoppedCircleJump
        G q a b u h R lam d ε χ
        true reverse w-1

      (if reverse then Hin w else Hout w) =
        d8RowMul
          (if reverse then Hout w else Hin w)
          (1+Δ)) := by
  have hGap : Disjoint (Ioo (Y band.castSucc) (Y band.succ)) (Set.range Y) := by
    apply Set.disjoint_left.mpr
    rintro _ ht ⟨j,rfl⟩
    have hl := hSort.lt_iff_lt.mp ht.1
    have hr := hSort.lt_iff_lt.mp ht.2
    change band.val < j.val at hl
    change j.val < band.val+1 at hr
    omega
  have hNe (t : ℝ) (ht : t∈marks) : w.im ≠ t := by
    intro he
    apply Set.disjoint_left.mp hGap hwY
    rw [he,hCalendar]
    exact Or.inr ht
  have hRows := actual_stopped_square_label_point_on_own_carrier G.E G.N G.R D
    G.Q.C₁ b χ Y T P bands bandOf hBand rows ord hLabels hCoords
  have hRow (y : ℝ) (hy : y∈Ioo (Y band.castSucc) (Y band.succ)) :
      cartPoint ((P.X band edge.castSucc.succ) y) y∈
        (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) src).closedSource := by
    have h := hRows band edge y hy
    rwa [hLabel] at h
  exact firstMode_upper_right_circle_ordinary_banks G c HS C hρ hRad hρR hWidth
    hLower hUpper hOrder hSeparate hUC hClip src arc hParent (P.X band edge.castSucc.succ)
    hRow hwY hX hAt hRight (hNe _ hExt.1) (hNe _ hExt.2)
    hCut

set_option maxHeartbeats 3200000 in
/-- Use the literal left upper circle banks on the same
native square edge and inherit both excluded extremal heights. -/
theorem firstMode_actual_square_upper_left_circle_ordinary
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (C : Chart G.Q (G.E true).chart.tip
      (G.F true) F₁ F₂
      (G.E true).chart.Z Z₁ 1)
    (hρ : 0<ε^8)
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hρR : ε^8<G.Q.R)
    (hWidth : ε^8<d8AxisFixedWidth G.Q)
    (hLower :
      (G.E false).chart.tip.im≤
        ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper :
      ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im≤
        (G.E true).chart.tip.im)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (hSeparate : 2*ε^8<
      ‖(G.E true).chart.tip-
        (G.E false).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (arc : Fin 24)
    (hParent :
      src.1=Sum.inl (true,Sum.inl arc))
    {L₀ : Bool→ℂ→ℂ} {r₀ S₀ dl₀ dh₀ K₀ : Bool→ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (G.E t).chart.tip (L₀ t)
      (r₀ t) (S₀ t) (dl₀ t) (dh₀ t) (K₀ t))
    {n : ℕ} (Y : Fin (n+2) → ℝ) (T : ℝ)
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T
      (⋃ j, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j))
    (bands : Set (ℝ×ℝ)) (bandOf : Fin (n+1) ≃ bands)
    (hBand : ∀ i, (bandOf i).1 = (Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ j : D8AugmentedHeightParent G.E G.N G.R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i) ≃ Sigma (fun j => Fin (rows (bandOf i) j).count))
    (hLabels : ∀ i e, P.label i e = (ord i e).1)
    (hCoords : ∀ i e t, P.X i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X (ord i e).2 t)
    (band : Fin (n+1)) (edge : Fin (P.m band))
    (hLabel : P.label band edge = Sum.inl src)
    (hSort : StrictMono Y)
    (marks : Finset ℝ) (hCalendar : Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ))
    (hExt : (G.E true).chart.tip.im-(G.E true).ρ∈marks ∧
      (G.E true).chart.tip.im+(G.E true).ρ∈marks)
    {w : ℂ}
    (hwY : w.im∈Ioo (Y band.castSucc) (Y band.succ))
    (hX : ContinuousAt (P.X band edge.castSucc.succ) w.im)
    (hAt : w.re=(P.X band edge.castSucc.succ) w.im)
    (hLeft : w.re<(G.E true).chart.tip.re)
    (hCut : w∉curvedCut b χ) :

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    let S := fun z =>
      firstModeLensRow
        (endpointCircleLensRegion true (G.F true z))
        q p a b u h R lam d ε χ c ell z

    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PU z)⁻¹)

    let Hout := fun z =>
      WithLp.toLp 2
        (S z ᵥ* firstModeOuterModelInv a b d χ z)

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    ContinuousAt S w →

    ContinuousAt PU w →

    IsUnit (PU w) →

    Tendsto H
      (𝓝[{z : ℂ | z.re<(P.X band edge.castSucc.succ) z.im}] w)
      (𝓝 ((Hout w).ofLp)) ∧

    Tendsto H
      (𝓝[{z : ℂ | (P.X band edge.castSucc.succ) z.im<z.re}] w)
      (𝓝 ((Hin w).ofLp)) ∧

    (∀ reverse : Bool,

      let Δ := firstModeStoppedCircleJump
        G q a b u h R lam d ε χ
        true reverse w-1

      (if reverse then Hin w else Hout w) =
        d8RowMul
          (if reverse then Hout w else Hin w)
          (1+Δ)) := by
  have hGap : Disjoint (Ioo (Y band.castSucc) (Y band.succ)) (Set.range Y) := by
    apply Set.disjoint_left.mpr
    rintro _ ht ⟨j,rfl⟩
    have hl := hSort.lt_iff_lt.mp ht.1
    have hr := hSort.lt_iff_lt.mp ht.2
    change band.val < j.val at hl
    change j.val < band.val+1 at hr
    omega
  have hNe (t : ℝ) (ht : t∈marks) : w.im ≠ t := by
    intro he
    apply Set.disjoint_left.mp hGap hwY
    rw [he,hCalendar]
    exact Or.inr ht
  have hRows := actual_stopped_square_label_point_on_own_carrier G.E G.N G.R D
    G.Q.C₁ b χ Y T P bands bandOf hBand rows ord hLabels hCoords
  have hRow (y : ℝ) (hy : y∈Ioo (Y band.castSucc) (Y band.succ)) :
      cartPoint ((P.X band edge.castSucc.succ) y) y∈
        (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) src).closedSource := by
    have h := hRows band edge y hy
    rwa [hLabel] at h
  exact firstMode_upper_left_circle_ordinary_banks G c HS C hρ hRad hρR hWidth
    hLower hUpper hOrder hSeparate hUC hClip src arc hParent (P.X band edge.castSucc.succ)
    hRow hwY hX hAt hLeft (hNe _ hExt.1) (hNe _ hExt.2)
    hCut

end
end Nuttall.DeficitII
