import Nuttall.DeficitIActualTrimmedSquareSortedGapEquiv
import Nuttall.DeficitIActualNativeWindowedEventStripExhaustion

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory
open scoped BigOperators Interval Topology
noncomputable section

set_option maxHeartbeats 3000000 in
/-- Actual central calendar step between the finite slab Cauchy sum
and fixed-square event DCT: exact equality of the per-band signed
fragment integral sum with the retained physical native source
integral. Every arclength interval comes from the same band's
inverse at its two trimmed endpoint heights. -/
theorem actual_stopped_square_native_fluxes_eq_windowed_event_trim
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ → ℝ)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (pole : ℂ) (k : Fin 2) (marks : Finset ℝ) {T δ : ℝ}
    (hB : -T∈marks) (hT : T∈marks) (hδ : 0<δ) {n : ℕ} :
    let J := D8StoppedArcIndex E M R
    let P := D8AugmentedHeightParent E M R
    let B := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    ∀ (band : Fin n ≃ B)
      (rows : ∀ e : B, ∀ p : P,
        D8HeightBandArcRows (d8AugmentedHeightParentCarrier E M R D C₁ b χ p) e.1.1 e.1.2)
      (m : Fin n → ℕ)
      (ord : ∀ i, Fin (m i) ≃ Sigma (fun p : P => Fin (rows (band i) p).count))
      (inv : ∀ e : B, ∀ j : J, Fin (rows e (Sum.inl j)).count → ℝ → ℝ),
    (∀ e j i v, v∈Ioo e.1.1 e.1.2 →
      inv e j i v∈(A j).support ∧
      (A j).point (inv e j i v)=TruncatedDeformation.cartPoint ((rows e (Sum.inl j)).X i v) v) →
    (∀ e : B, e.1.1+δ≤e.1.2-δ) →
    (∀ e j i, ∃ l r : ℝ, (StrictMonoOn (y j) (Icc l r) ∨ StrictAntiOn (y j) (Icc l r)) ∧
      ∀ v∈Ioo e.1.1 e.1.2, inv e j i v ∈ Icc l r) →
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    let endpoints := fun (e : B) (j : J) (i : Fin (rows e (Sum.inl j)).count) =>
      (min (inv e j i (e.1.1+δ)) (inv e j i (e.1.2-δ)),
       max (inv e j i (e.1.1+δ)) (inv e j i (e.1.2-δ)))
    let val : ∀ (e : B) (p : P), Fin (rows e p).count → ℂ := fun e p =>
      match p with
      | Sum.inl j => fun i => ∫ s in (endpoints e j i).1..(endpoints e j i).2, G j s
      | Sum.inr _ => fun _ => 0
    (∑ i : Fin n, ∑ e : Fin (m i), val (band i) (ord i e).1 (ord i e).2) =
      ∑ j, ∫ s in ((A j).support ∩ {t : ℝ | ∀ u∈marks, δ≤|y j t-u|}) ∩
        {t : ℝ | |y j t|≤T}, G j s := by
  intro J P B A y G band rows m ord inv hInv hWidth hMono hInt endpoints val
  classical
  have hReindex := actual_sorted_square_native_flux_reindex E M R circle kind Hminus Δ pole k
    marks T band (fun e p => (rows e p).count) m ord endpoints
  change (∑ i : Fin n, ∑ e : Fin (m i), val (band i) (ord i e).1 (ord i e).2) = _ at hReindex
  rw [hReindex]
  apply Finset.sum_congr rfl
  intro j _
  have hS := actual_native_square_trimmed_fragment_integral_sum E M R j marks hB hT hδ (G j)
    (fun e => rows e (Sum.inl j)) (fun e => inv e j) (fun e i v hv => hInv e j i v hv)
    hWidth (fun e i => hMono e j i) (hInt j)
  rw [←hS,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  let u := (endpoints e j i).1
  let v := (endpoints e j i).2
  have huv : u ≤ v := (min_le_left _ _).trans (le_max_left _ _)
  rw [intervalIntegral.integral_of_le huv]
  exact (MeasureTheory.integral_Icc_eq_integral_Ioc' (measure_singleton u)).symm

end
end Nuttall.DeficitI
