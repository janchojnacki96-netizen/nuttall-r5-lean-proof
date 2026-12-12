import Nuttall.DeficitIActualStoppedHGrowingPhysicalHeightAtlases
import Nuttall.DeficitIActualStoppedHAugmentedBandHBandsOfW

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval BigOperators
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Install every regular-band receipt into the exact calendar/atlas
structure consumed by the verified growing-square Cauchy theorem.
The chosen native inverse is shared with P.start/P.stop and hCover;
the edge integrals are produced by the actual W, not passed in. -/
theorem actual_stopped_H_square_band_receipts_of_W
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    {Sasm : Set ℂ} {βquant : ℝ}
    (Wdata : D10NativeBoundaryData E M R (q:ℝ) ρ βquant Sasm
      (d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell))
    {n : ℕ} (Y : Fin (n+2)→ℝ) (T : ℝ) (pole : ℂ) (k : Fin 2)
    (P : D8StoppedSquareBandCoordinates E M R Y T
      (⋃ j, d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ j))
    (lb ub : ∀ i : Fin (n+1), Fin (P.m i)→ℝ)
    (inv : ∀ i : Fin (n+1), Fin (P.m i)→ℝ→ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let carrier := ⋃ j, d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ j
    let HH := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell
    let H := fun z => (HH z).ofLp k
    let lo := fun i : Fin (n+1) => Y i.castSucc
    let hi := fun i : Fin (n+1) => Y i.succ
    let α := fun (δ : ℝ) (i : Fin (n+1)) => lo i+δ
    let β := fun (δ : ℝ) (i : Fin (n+1)) => hi i-δ
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation Wdata.circle Wdata.kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Wdata.Hminus j s) (Wdata.Δ j s)).ofLp k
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
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      ∑ i, (∑ e : Fin (P.m i), localNative δ i e) = ∑ j, ∫ s in trim j δ, G j s) →
    D8StoppedSquareBandReceipts P H Wdata.circle Wdata.kind Wdata.Hminus Wdata.Δ pole k := by
  intro A carrier HH H lo hi α β G trim localNative hPole hWall hLoc hNatOrd hAux hFrag hEvt hCover
  refine ⟨hCover,?_⟩
  filter_upwards [hEvt] with δ hδ i
  obtain ⟨hα,hαβ,hβ,hEnds,hCap⟩ := hδ i
  have hY (y : ℝ) (hy : y∈Icc (α δ i) (β δ i)) : y∈Ioo (lo i) (hi i) :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hWall' (y : ℝ) (hy : y∈Icc (α δ i) (β δ i)) :
      ContinuousAt H (cartPoint (P.X i 0 y) y) ∧
      ContinuousAt H (cartPoint (P.X i (Fin.last (P.m i+1)) y) y) := by
    rw [P.first i y (hY y hy),P.last i y (hY y hy)]
    exact hWall y
  have hCap' (y : ℝ) (hy : y∈({α δ i,β δ i} : Set ℝ)) :
      IntervalIntegrable (fun x : ℝ => H (cartPoint x y)/(cartPoint x y-pole))
        volume (P.X i 0 y) (P.X i (Fin.last (P.m i+1)) y) := by
    have hI : y∈Icc (α δ i) (β δ i) := by
      simp only [mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with he|he <;> subst y
      · exact ⟨le_rfl,hαβ.le⟩
      · exact ⟨hαβ.le,le_rfl⟩
    rw [P.first i y (hY y hI),P.last i y (hY y hI)]
    exact hCap y hy
  obtain ⟨hL,hR,hC,hE⟩ := actual_stopped_H_one_augmented_band_hBands_of_W E Q F q p a b u h R₀ lam d ε ρ χ c ell
    M R D Wdata pole k (P.X i) (P.X₁ i) (P.label i) (lb i) (ub i) (inv i) hα hαβ hβ
    hPole (P.strict i) (fun e y hy => (P.jets i e y hy).1)
    (fun e y hy => (P.jets i e y hy).2.continuousAt.continuousWithinAt)
    (P.fibres i) (hLoc i) hWall'
    (fun e j hj y hy => hNatOrd i e j hj y (hY y hy))
    (fun e j hj y hy => hAux i e j hj y (hY y hy))
    (hFrag i) hCap'
  refine ⟨hL,hR,hC,?_⟩
  intro e
  have hFlux := hE e
  cases he : P.label i e with
  | inl j =>
    obtain ⟨hs,ht⟩ := hEnds e j he
    simpa only [localNative,he,hs,ht] using hFlux
  | inr j =>
    simpa only [localNative,he] using hFlux

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_square_band_receipts_of_W
