import Nuttall.DeficitIIFirstModeSortedNativeFlux
import Nuttall.DeficitIIFirstModeSortedFaceCompletion
import Nuttall.DeficitIActualStoppedHGrowingPhysicalHeightAtlases

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval
noncomputable section

set_option maxHeartbeats 5500000 in
/-- Put the actual fixed-W scalar edge integrals into one genuine
regular augmented height band. Both face completions are produced by
the checked physical face theorem before evaluating native flux.
Auxiliary edges use their common ordinary value and contribute zero;
native edges use the exact selected fragment and the same W probes. -/
theorem firstMode_one_augmented_band_from_native_probes
    {ν : Type*} {lProbe : Filter ν} [lProbe.NeBot]
    (probe : Bool → ν → ℝ) (hProbe : ∀ f, Tendsto (probe f) lProbe (𝓝[>] (0:ℝ)))
    (HH : ℂ → D8Row) (E : Bool → CauchyLensEndpointAssemblyData)
    (b C₁ : ℝ) (χ : ℝ → ℝ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (E t).chart.tip (L t)
      (r t) (S t) (dlo t) (dhi t) (K t))
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (Hminus Hplus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (pole : ℂ) (k : Fin 2) {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ) (label : Fin n → D8AugmentedHeightParent E M R)
    (lb ub : Fin n→ℝ) (inv : Fin n→ℝ→ℝ)
    {lo hi α β : ℝ} (hα : lo < α) (hαβ : α < β) (hβ : β < hi) :
    let carrier := ⋃ j, d8AugmentedHeightParentCarrier E M R D C₁ b χ j
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let H := fun z => (HH z).ofLp k
    let G := fun i : Fin (n+1) => extendFrom (physicalHorizontalStripFace X α β i) H
    let Wᵢ := fun (i : Fin (n+1)) z => G i z/(z-pole)
    let Lᵢ := fun i : Fin (n+1) => graphUpward (Wᵢ i) α β (X i.castSucc) (X₁ i.castSucc)
    let Rᵢ := fun i : Fin (n+1) => graphUpward (Wᵢ i) α β (X i.succ) (X₁ i.succ)
    let native := fun i : Fin n =>
      match label i with
      | Sum.inl j =>
        let o := d8StoppedContourOrientation circle kind j.1
        ∫ s in min (inv i α) (inv i β)..max (inv i α) (inv i β),
          cauchyArcCauchyScale (o:ℂ)*((A j).tangent s/((A j).point s-pole))*
            (d8RowMul (Hminus j s) (Δ j s)).ofLp k
      | Sum.inr _ => 0
    pole∉carrier →
    (∀ y∈Ioo lo hi, StrictMono (fun e => X e y)) →
    (∀ e y, y∈Ioo lo hi → HasDerivAt (X e) (X₁ e y) y) →
    (∀ e, ContinuousOn (X₁ e) (Ioo lo hi)) →
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ e, z.re=X e z.im) →
    (∀ z, z.im∈Ioo lo hi → z∉carrier → AnalyticAt ℂ H z) →
    (∀ y∈Icc α β, ContinuousAt H (cartPoint (X 0 y) y) ∧
      ContinuousAt H (cartPoint (X (Fin.last (n+1)) y) y)) →
    (∀ i : Fin n, ∀ j, label i=Sum.inl j → ∀ y∈Icc α β, ∀ t : Fin 2, ∃ w e : ℂ,
      Tendsto (fun z => (HH z).ofLp t) (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}]
        (cartPoint (X i.castSucc.succ y) y)) (𝓝 w) ∧
      Tendsto (fun z => (HH z).ofLp t) (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}]
        (cartPoint (X i.castSucc.succ y) y)) (𝓝 e)) →
    (∀ i : Fin n, ∀ j, label i=Sum.inr j → ∀ y∈Icc α β, ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 v)) →
    (∀ (i : Fin n) j, label i=Sum.inl j →
      let y := fun s => ((A j).point s).im
      (StrictMonoOn y (Icc (lb i) (ub i)) ∨ StrictAntiOn y (Icc (lb i) (ub i))) ∧
      (∀ s∈Ioo (lb i) (ub i), HasDerivAt (A j).point ((A j).tangent s) s) ∧
      ContinuousOn (fun s => ((A j).tangent s).im) (Ioo (lb i) (ub i)) ∧
      (∀ t∈Ioo lo hi,
        inv i t∈Ioo (lb i) (ub i) ∧ y (inv i t)=t ∧
        (A j).point (inv i t)=cartPoint (X i.castSucc.succ t) t ∧
        X₁ i.castSucc.succ t=((A j).tangent (inv i t)).re/((A j).tangent (inv i t)).im ∧
        ((A j).tangent (inv i t)).im≠0) ∧
      (∀ t∈Ioo lo hi, inv i t∈(A j).support)) →
    (∀ i j, label i=Sum.inl j →
      let o := d8StoppedContourOrientation circle kind j.1
      let S := uIoc (min (inv i α) (inv i β)) (max (inv i α) (inv i β))
      o≠0 ∧
      (∀ᵐ s ∂(volume : Measure ℝ), s∈S →
        Hplus j s=d8RowMul (Hminus j s) (1+Δ j s)) ∧
      (∀ᵐ s ∂(volume : Measure ℝ), s∈S → ∀ t : Fin 2,
        Tendsto (fun v => (HH (openedLipPhysicalNormal ((A j).point s)
          ((A j).tangent s) o (probe true v))).ofLp t) lProbe (𝓝 ((Hplus j s).ofLp t)) ∧
        Tendsto (fun v => (HH (openedLipPhysicalNormal ((A j).point s)
          ((A j).tangent s) (-o) (probe false v))).ofLp t) lProbe (𝓝 ((Hminus j s).ofLp t)))) →
    (∀ y∈({α,β} : Set ℝ), IntervalIntegrable (fun t : ℝ => H (cartPoint t y)/(cartPoint t y-pole))
      volume (X 0 y) (X (Fin.last (n+1)) y)) →
    (∀ (f : Fin (n+1)) y, y∈Icc α β → ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | X f.castSucc z.im < z.re}] (cartPoint (X f.castSucc y) y)) (𝓝 v)) ∧
    (∀ (f : Fin (n+1)) y, y∈Icc α β → ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re < X f.succ z.im}] (cartPoint (X f.succ y) y)) (𝓝 v)) ∧
    (∀ y∈({α,β} : Set ℝ), IntervalIntegrable (fun t : ℝ => H (cartPoint t y)/(cartPoint t y-pole))
      volume (X 0 y) (X (Fin.last (n+1)) y)) ∧
    (∀ i : Fin n, cauchyArcCauchyScale 1 * (Rᵢ i.castSucc - Lᵢ i.succ) = native i) := by
  intro carrier A H G Wᵢ Lᵢ Rᵢ native hPole hOrd hDX hDX₁ hFib hLoc hWall hNatOrd hAux hFrag hProbeData hCap
  have hyI (y : ℝ) (hy : y∈Icc α β) : y∈Ioo lo hi := ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hX (i : Fin (n+2)) : ContinuousOn (X i) (Icc α β) :=
    fun y hy => (hDX i y (hyI y hy)).continuousAt.continuousWithinAt
  have hOrd' (y : ℝ) (hy : y∈Icc α β) := hOrd y (hyI y hy)
  have hEdge (i : Fin n) (y : ℝ) (hy : y∈Icc α β) : ∃ w e : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 w) ∧
      Tendsto H (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 e) := by
    cases ht : label i with
    | inl j => exact hNatOrd i j ht y hy k
    | inr j =>
      obtain ⟨v,hW,hE⟩ := hAux i j ht y hy
      exact ⟨v,v,hW,hE⟩
  have hInterior (e : Fin (n+2)) (h₀ : e≠0) (h₁ : e≠Fin.last (n+1)) :
      ∃ i : Fin n, i.castSucc.succ=e := by
    have hzero : e.val≠0 := fun he => h₀ (Fin.ext he)
    have hlast : e.val≠n+1 := fun he => h₁ (Fin.ext he)
    let i : Fin n := ⟨e.val-1, by omega⟩
    exact ⟨i,Fin.ext (by change e.val-1+1=e.val; omega)⟩
  have hLeft (f : Fin (n+1)) (y : ℝ) (hy : y∈Icc α β) :
      ∃ v : ℂ, Tendsto H (𝓝[{z : ℂ | X f.castSucc z.im<z.re}] (cartPoint (X f.castSucc y) y)) (𝓝 v) := by
    by_cases h0 : f.castSucc = 0
    · rw [h0]
      exact ⟨H _, (hWall y hy).1.tendsto.mono_left nhdsWithin_le_nhds⟩
    · have h1 : f.castSucc ≠ Fin.last (n+1) := by
        intro he
        have h := congrArg Fin.val he
        change f.val=n+1 at h
        omega
      obtain ⟨i,hi⟩ := hInterior f.castSucc h0 h1
      obtain ⟨w,e,hw,he⟩ := hEdge i y hy
      rw [←hi]
      exact ⟨e,he⟩
  have hRight (f : Fin (n+1)) (y : ℝ) (hy : y∈Icc α β) :
      ∃ v : ℂ, Tendsto H (𝓝[{z : ℂ | z.re<X f.succ z.im}] (cartPoint (X f.succ y) y)) (𝓝 v) := by
    by_cases h1 : f.succ = Fin.last (n+1)
    · rw [h1]
      exact ⟨H _, (hWall y hy).2.tendsto.mono_left nhdsWithin_le_nhds⟩
    · have h0 : f.succ ≠ 0 := by
        intro he
        have h := congrArg Fin.val he
        change f.val+1=0 at h
        omega
      obtain ⟨i,hi⟩ := hInterior f.succ h0 h1
      obtain ⟨w,e,hw,he⟩ := hEdge i y hy
      rw [←hi]
      exact ⟨w,hw⟩
  have hComp (i : Fin (n+1)) : ContinuousOn (G i) (physicalClosedHorizontalStripFace X α β i) :=
    (firstMode_sorted_face_completion_of_literal_row H carrier X X₁ i hα hαβ hβ
      hOrd hDX hFib hLoc (hLeft i) (hRight i)).1
  have hNat (i : Fin n) (j : D8StoppedArcIndex E M R) (hj : label i=Sum.inl j) :
      cauchyArcCauchyScale 1 * (Rᵢ i.castSucc-Lᵢ i.succ)=native i := by
    obtain ⟨hMon,hJet,hVel,hInv,hSupp⟩ := hFrag i j hj
    have hMiss (y : ℝ) (hy : y∈Icc α β) : cartPoint (X i.castSucc.succ y) y≠pole := by
      intro he
      apply hPole
      refine mem_iUnion_of_mem (Sum.inl j) ?_
      change pole ∈ (A j).closedSource
      rw [←he,←(hInv y (hyI y hy)).2.2.1]
      exact subset_closure (mem_image_of_mem _ (hSupp y (hyI y hy)))
    obtain ⟨hNZ,hJump,hNormal⟩ := hProbeData i j hj
    have hK := firstMode_sorted_native_edge_flux_from_actual_normal_probes
      probe hProbe HH E M R circle kind hCircle j (Hminus j) (Hplus j) (Δ j)
      pole k X X₁ i (inv i) (l:=lb i) (r:=ub i) hα hαβ hβ
      hX hOrd' hMiss ((hDX₁ i.castSucc.succ).mono (fun y hy => hyI y hy))
      (by simpa only [WithLp.ofLp_toLp] using hComp i.castSucc)
      (by simpa only [WithLp.ofLp_toLp] using hComp i.succ)
      hMon hJet hVel hInv hJump hNZ (fun t ht => hDX i.castSucc.succ t (hyI t ht))
      (hNatOrd i j hj) hNormal
    simpa only [native,hj,WithLp.ofLp_toLp,Rᵢ,Lᵢ,Wᵢ,G] using hK
  refine ⟨hLeft,hRight,hCap,?_⟩
  intro i
  cases ht : label i with
  | inl j => exact hNat i j ht
  | inr j =>
    have hZ := firstMode_sorted_artificial_edge_flux_zero H X X₁ i hαβ hX hOrd' pole
      (hAux i j ht)
    have hZero : Rᵢ i.castSucc - Lᵢ i.succ = 0 := hZ
    simp only [native,ht,hZero,mul_zero]

end
end Nuttall.DeficitII
