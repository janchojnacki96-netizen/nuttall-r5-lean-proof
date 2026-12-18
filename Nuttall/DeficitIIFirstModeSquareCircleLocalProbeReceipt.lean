import Nuttall.DeficitIIFirstModeSquareUpperCircleTrimProbes
import Nuttall.DeficitIIFirstModeSquareLowerCircleTrimProbes
import Nuttall.DeficitIIFirstModeSquareLowerCircleProbesOfCalendar
import Nuttall.DeficitIIFirstModeTrimInverseGraphRoundtrip
import Nuttall.DeficitIIFirstModeSquareLowerCircleBanksOfCalendar
import Nuttall.DeficitIIFirstModeCircleOrdinaryToNativeProbe
import Nuttall.DeficitIIFirstModeActualNativeLowerCircleBanksOfCalendar
import Nuttall.DeficitIActualStoppedSquareNativeFragmentsOnSameP

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph OuterReflection OuterLog Airy Airy.Saddle
open scoped Topology Matrix BigOperators ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

/-- On either physical endpoint circle the exact a.e. probe and jump receipt on the original trim. -/
theorem firstMode_square_circle_local_probe_receipt_of_calendar
    {ν : Type*} {lProbe : Filter ν}
    (probe : Bool→ν→ℝ) (hProbe : ∀ t, Tendsto (probe t) lProbe (𝓝[>] (0:ℝ)))
    {q p : ℕ} {a b u h R lam d ε Xr L η B Bcap M : ℝ} {χ : ℝ→ℝ} {W : Set ℂ}
    (G : D10ActualStoppedContour)
    {Lc F₁ F₂ : Bool→ℂ→ℂ} {dl dh : Bool→ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (G.E t).chart.tip (Lc t) G.Q.R G.Q.S (dl t) (dh t) G.Q.K)
    (C : ∀ t, Chart G.Q (G.E t).chart.tip (G.F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (if t then 1 else -1))
    (hZ : ∀ t, (G.E t).chart.Z=(D t).Z)
    (hChart : ∀ t, G.F t = fun z => Lc t (z-(G.E t).chart.tip))
    (hTip : ∀ t : Bool, (G.E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (G.E t).o=if t then I else -I)
    (hRad : ∀ t, (G.E t).ρ=ε^8)
    (hq : 0<q) (hd : 0<d) (hρ : 0<ε^8)
    (hdhi : ∀ t, 0<dh t) (hC : ∀ t, 2*dh t≤G.Q.C₁) (hM : 1<M)
    (HS : SzegoLocalTubeData a b Xr L η B Bcap χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W)
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hu : 0<u) (hρR : 2*ε^8≤G.Q.R) (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hClip : G.Q.C₁*ε^8 < G.Q.S)
    (hAxis : ∀ tip t, t∈Icc 0 G.Q.S → (D tip).Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), (D false).Z (conj z)=conj ((D true).Z z))
    (hWidth : ε^8<d8AxisFixedWidth G.Q)
    (hLower : (G.E false).chart.tip.im≤((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper : ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im≤(G.E true).chart.tip.im)
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false≤d8ActualStoppedLensSeam G.E G.Q true)
    (hSeparate : 2*ε^8<‖(G.E false).chart.tip-(G.E true).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (tip : Bool) (slot : Fin 24) (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,.inl slot))).count)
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
    (hSort : StrictMono Y)
    (marks : Finset ℝ) (hCalendar : Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ))
    (h0 : (0:ℝ)∈marks)
    (hExt : (G.E tip).chart.tip.im-(G.E tip).ρ∈marks ∧
      (G.E tip).chart.tip.im+(G.E tip).ρ∈marks)
    (circle : Bool→ℝ) (kind : Bool→D8StoppedLipParent→D8StoppedContinuationDirection)
    (hCircle : circle tip=1 ∨ circle tip= -1) 
    (inv : ℝ→ℝ) {l r α β : ℝ}
    (hα : Y band.castSucc<α) (hαβ : α≤β) (hβ : β<Y band.succ) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inl (tip,.inl slot),child⟩
    let X := P.X band edge.castSucc.succ
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R)
    let carrier := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ
    P.label band edge = Sum.inl j →
    (∀ i k, i≠k → ∀ v∈carrier i∩carrier k, v.im∈marks) →
    (∀ v∈(A j).closedSource, v∈curvedCut b χ → v.im∈marks) →
    (∀ (k : Option Bool) v, v∈(A j).closedSource →
      v∈d8InternalAiryUnitAxis (D tip) (actualInternalAiryDirection (actualAuxAiryDirection k)) G.Q.C₁ (G.E tip).ρ →
      v.im∈marks) →
    (StrictMonoOn (fun s => ((A j).point s).im) (Icc l r) ∨
      StrictAntiOn (fun s => ((A j).point s).im) (Icc l r)) →
    (∀ t∈Ioo (Y band.castSucc) (Y band.succ),
      inv t∈Ioo l r ∧ ((A j).point (inv t)).im=t ∧
      (A j).point (inv t)=cartPoint (X t) t ∧ inv t∈(A j).support) →
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (q:ℝ) (ε^8) a b d χ (G.F true) φ
    let ell := upperVerticalGConstant a u h R lam ε
    let Ptip := if tip then PU else lowerParametrixReflection PU
    let S := fun z => firstModeLensRow (endpointCircleLensRegion tip (G.F tip z))
      q p a b u h R lam d ε χ c ell z
    let Hin := fun w => WithLp.toLp 2 (S w ᵥ* (Ptip w)⁻¹)
    let Hout := fun w => WithLp.toLp 2 (S w ᵥ* firstModeOuterModelInv a b d χ w)
    let H := fun z => (firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell z).ofLp
    let rev := decide (circle tip=1)
    let Hp := fun s => if rev then Hin ((A j).point s) else Hout ((A j).point s)
    let Hm := fun s => if rev then Hout ((A j).point s) else Hin ((A j).point s)
    let Δ := fun s => firstModeStoppedCircleJump G q a b u h R lam d ε χ tip rev ((A j).point s)-1
    let o := d8StoppedContourOrientation circle kind j.1
    let T₀ := uIoc (min (inv α) (inv β)) (max (inv α) (inv β))
    o≠0 ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s∈T₀ → Hp s=d8RowMul (Hm s) (1+Δ s)) ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s∈T₀ → ∀ k : Fin 2,
      Tendsto (fun v => H (openedLipPhysicalNormal ((A j).point s)
        ((A j).tangent s) o (probe true v)) k) lProbe (𝓝 ((Hp s).ofLp k)) ∧
      Tendsto (fun v => H (openedLipPhysicalNormal ((A j).point s)
        ((A j).tangent s) (-o) (probe false v)) k) lProbe (𝓝 ((Hm s).ofLp k))) := by
  intro j X A carrier hLabel hContact hOld hAux hMon hInv₀ φ PU ell Ptip S Hin Hout H rev Hp Hm Δ o T₀
  have hSide (s : ℝ) (hs : s∈T₀) : s∈uIcc (inv α) (inv β) := by
    change s∈uIoc (min (inv α) (inv β)) (max (inv α) (inv β)) at hs
    rw [uIoc_of_le (min_le_max)] at hs
    exact ⟨hs.1.le,hs.2⟩
  have hO : o=circle tip := rfl
  have hAll (s : ℝ) (hs : s∈T₀) :
      Hp s=d8RowMul (Hm s) (1+Δ s) ∧
      ∀ k : Fin 2,
        Tendsto (fun v => H (d10StoppedProbe circle kind 1 v j s) k) (𝓝[>] (0:ℝ)) (𝓝 ((Hp s).ofLp k)) ∧
        Tendsto (fun v => H (d10StoppedProbe circle kind (-1) v j s) k) (𝓝[>] (0:ℝ)) (𝓝 ((Hm s).ofLp k)) := by
    cases tip
    · have hL := firstMode_square_lower_circle_trim_probes_and_jump (h:=h) (R:=R) (lam:=lam)
        G D C hZ hChart hTip hOut hRad hq hd hρ hdhi hC hM HS c hI hu hρR hρS hSmall
        hClip hAxis hEven hInv hWidth hLower hUpper hOrder hSeparate hUC slot child
        Y T P bands bandOf hBand rows ord hLabels hCoords band edge hSort marks hCalendar h0 hExt
        circle kind hCircle inv hα hαβ hβ hLabel hContact hOld hAux hMon hInv₀ s (hSide s hs)
      simpa only [Hp,Hm,Hin,Hout,Ptip,Bool.false_eq_true,if_false] using hL
    · have hSep : 2*ε^8<‖(G.E true).chart.tip-(G.E false).chart.tip‖ := by
        rwa [norm_sub_rev]
      have hU := firstMode_square_upper_circle_trim_probes_and_jump (h:=h) (R:=R) (lam:=lam)
        G D C hZ hChart hTip hOut hRad hq hd hρ hdhi hC hM HS c hI hu hρR hρS hSmall
        hClip hAxis hWidth hLower hUpper hOrder hSep hUC slot child
        Y T P bands bandOf hBand rows ord hLabels hCoords band edge hSort marks hCalendar h0 hExt
        circle kind hCircle inv hα hαβ hβ hLabel hContact hOld hAux hMon hInv₀ s (hSide s hs)
      simpa only [Hp,Hm,Hin,Hout,Ptip,if_true] using hU
  have hNZ : o≠0 := by
    rw [hO]
    rcases hCircle with hc|hc <;> norm_num [hc]
  refine ⟨hNZ,Filter.Eventually.of_forall (fun s hs => (hAll s hs).1),?_⟩
  apply Filter.Eventually.of_forall
  intro s hs k
  obtain ⟨hp,hm⟩ := (hAll s hs).2 k
  simpa only [d10StoppedProbe,d10StoppedOrientation,d10StoppedSource,openedLipPhysicalNormal,o,mul_one,mul_neg_one,Function.comp_def] using
    And.intro (hp.comp (hProbe true)) (hm.comp (hProbe false))

end
end Nuttall.DeficitII
