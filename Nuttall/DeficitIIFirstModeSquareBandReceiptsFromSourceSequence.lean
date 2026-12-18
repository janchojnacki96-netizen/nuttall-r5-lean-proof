import Nuttall.DeficitIIFirstModeSquareBandReceipts
import Nuttall.DeficitIIFirstModeSquareProbesFromSourceSequence

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval BigOperators
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Build the exact Cauchy square receipts using a single actual native probe sequence for all edges. The local normal traces follow from the physical inverse fragments and the global banks; they are not extra premises. -/
theorem firstMode_square_band_receipts_from_actual_source_sequence
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (HH : ℂ → D8Row) (stop : D10ActualStoppedContour)
    (b C₁ : ℝ) (χ : ℝ → ℝ)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (stop.E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (Hminus Hplus : D8StoppedArcIndex stop.E stop.N stop.R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex stop.E stop.N stop.R → ℝ → D8JumpMatrix)
    {n : ℕ} (Y : Fin (n+2)→ℝ) (T : ℝ) (pole : ℂ) (k : Fin 2)
    (P : D8StoppedSquareBandCoordinates stop.E stop.N stop.R Y T
      (⋃ j, d8AugmentedHeightParentCarrier stop.E stop.N stop.R D C₁ b χ j))
    (lb ub : ∀ i : Fin (n+1), Fin (P.m i)→ℝ)
    (inv : ∀ i : Fin (n+1), Fin (P.m i)→ℝ→ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents stop.E stop.N stop.R)
    let carrier := ⋃ j, d8AugmentedHeightParentCarrier stop.E stop.N stop.R D C₁ b χ j
    let H := fun z => (HH z).ofLp k
    let lo := fun i : Fin (n+1) => Y i.castSucc
    let hi := fun i : Fin (n+1) => Y i.succ
    let α := fun (δ : ℝ) (i : Fin (n+1)) => lo i+δ
    let β := fun (δ : ℝ) (i : Fin (n+1)) => hi i-δ
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let trim := fun j δ => ((A j).support ∩
      {s : ℝ | ∀ v∈Set.range Y, δ≤|((A j).point s).im-v|}) ∩ {s : ℝ | |((A j).point s).im|≤T}
    let localNative := fun (δ : ℝ) (i : Fin (n+1)) (j : Fin (P.m i)) =>
      match P.label i j with
      | Sum.inl l => ∫ s in P.start δ i j..P.stop δ i j, G l s
      | Sum.inr _ => 0
    pole∉carrier →
    (∀ t : ℝ, ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t)) →
    (∀ i z, z.im∈Ioo (lo i) (hi i) → z∉carrier → AnalyticAt ℂ H z) →
    (∀ i e j, P.label i e=Sum.inl j → ∀ y∈Ioo (lo i) (hi i), ∀ t : Fin 2, ∃ w v : ℂ,
      Tendsto (fun z => (HH z).ofLp t) (𝓝[{z : ℂ | z.re<P.X i e.castSucc.succ z.im}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 w) ∧
      Tendsto (fun z => (HH z).ofLp t) (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im<z.re}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v)) →
    (∀ i e j, P.label i e=Sum.inr j → ∀ y∈Ioo (lo i) (hi i), ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<P.X i e.castSucc.succ z.im}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im<z.re}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v)) →
    (∀ i e j, P.label i e=Sum.inl j →
      let y := fun s => ((A j).point s).im
      (StrictMonoOn y (Icc (lb i e) (ub i e)) ∨ StrictAntiOn y (Icc (lb i e) (ub i e))) ∧
      (∀ s∈Ioo (lb i e) (ub i e), HasDerivAt (A j).point ((A j).tangent s) s) ∧
      ContinuousOn (fun s => ((A j).tangent s).im) (Ioo (lb i e) (ub i e)) ∧
      (∀ t∈Ioo (lo i) (hi i),
        inv i e t∈Ioo (lb i e) (ub i e) ∧ y (inv i e t)=t ∧
        (A j).point (inv i e t)=cartPoint (P.X i e.castSucc.succ t) t ∧
        P.X₁ i e.castSucc.succ t=((A j).tangent (inv i e t)).re/((A j).tangent (inv i e t)).im ∧
        ((A j).tangent (inv i e t)).im≠0) ∧
      (∀ t∈Ioo (lo i) (hi i), inv i e t∈(A j).support)) →
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i,
      lo i<α δ i ∧ α δ i<β δ i ∧ β δ i<hi i ∧
      (∀ e j, P.label i e=Sum.inl j →
        P.start δ i e=min (inv i e (α δ i)) (inv i e (β δ i)) ∧
        P.stop δ i e=max (inv i e (α δ i)) (inv i e (β δ i))) ∧
      (∀ y∈({α δ i,β δ i} : Set ℝ),
        IntervalIntegrable (fun x : ℝ => H (cartPoint x y)/(cartPoint x y-pole)) volume (-T) T)) →
    (∀ j, ∀ᵐ s ∂(volume : Measure ℝ).restrict (A j).support,
      Hplus j s = d8RowMul (Hminus j s) (1+Δ j s) ∧
      Tendsto (fun n => HH (d10StoppedProbe circle kind 1 (κ n) j s)) atTop (𝓝 (Hplus j s)) ∧
      Tendsto (fun n => HH (d10StoppedProbe circle kind (-1) (κ n) j s)) atTop (𝓝 (Hminus j s))) →
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      ∑ i, (∑ e : Fin (P.m i), localNative δ i e) = ∑ j, ∫ s in trim j δ, G j s) →
    D8StoppedSquareBandReceipts P H circle kind Hminus Δ pole k := by
  intro A carrier H lo hi α β G trim localNative hPole hWall hLoc hNatOrd hAux hFrag hEvt hBanks hCover
  have hSmall : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i, lo i < α δ i ∧ α δ i ≤ β δ i ∧ β δ i < hi i :=
    hEvt.mono (fun _ h i => ⟨(h i).1,(h i).2.1.le,(h i).2.2.1⟩)
  have hLocal := firstMode_square_local_native_probes_of_source_sequence stop circle kind hCircle
    κ HH Hplus Hminus Δ P lb ub inv
    (by
      intro i e j he
      obtain ⟨hMono,_,_,hI,hS⟩ := hFrag i e j he
      refine ⟨hMono,?_⟩
      intro t ht
      obtain ⟨hOpen,hY,hPoint,_,_⟩ := hI t ht
      exact ⟨hOpen,hY,hPoint,hS t ht⟩)
    hBanks hSmall
  refine firstMode_square_band_receipts_from_native_probes (lProbe:=atTop) (fun (_ : Bool) => κ)
    (fun _ => hκ) HH stop.E b C₁ χ stop.N stop.R D circle kind hCircle Hminus Hplus Δ
    Y T pole k P lb ub inv hPole hWall hLoc hNatOrd hAux hFrag hEvt hLocal ?_
  filter_upwards [hCover] with δ hδ
  refine Eq.trans ?_ hδ
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro e _
  cases he : P.label i e <;> simp only [localNative,he] <;> rfl

end
end Nuttall.DeficitII
