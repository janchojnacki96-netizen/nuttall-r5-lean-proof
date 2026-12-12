import Nuttall.DeficitIActualStoppedHSortedEdgeOrdinaryBanks

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Interval Topology
noncomputable section

/-- The weighted graph integrands needed by the native signed
height substitution are continuous on the actual compact trim,
because the same closed neighboring faces have already been
completed. No analytic or derivative regularity at event endpoints
outside this trim is assumed. -/
theorem actual_stopped_H_sorted_native_edge_weighted_integrability
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (k : Fin 2) {n : ℕ} (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {α β : ℝ} (hαβ : α ≤ β)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t)) (pole : ℂ) :
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp k
    let west := extendFrom (physicalHorizontalStripFace X α β i.castSucc) H
    let east := extendFrom (physicalHorizontalStripFace X α β i.succ) H
    let mid := i.castSucc.succ
    let FW := fun w => west w/(w-pole)
    let FE := fun w => east w/(w-pole)
    (∀ y∈Icc α β, cartPoint (X mid y) y ≠ pole) →
    ContinuousOn (X₁ mid) (Icc α β) →
    ContinuousOn west (physicalClosedHorizontalStripFace X α β i.castSucc) →
    ContinuousOn east (physicalClosedHorizontalStripFace X α β i.succ) →
    ContinuousOn (fun t : ℝ => ((X₁ mid t:ℂ)+I) *
      (FW ((X mid t:ℂ)+(t:ℂ)*I) - FE ((X mid t:ℂ)+(t:ℂ)*I))) (Icc α β) ∧
    IntervalIntegrable (fun t : ℝ => ((X₁ mid t:ℂ)+I)*FW ((X mid t:ℂ)+(t:ℂ)*I)) volume α β ∧
    IntervalIntegrable (fun t : ℝ => ((X₁ mid t:ℂ)+I)*FE ((X mid t:ℂ)+(t:ℂ)*I)) volume α β := by
  intro H west east mid FW FE hMiss hJet hW hE
  let P := fun t : ℝ => cartPoint (X mid t) t
  have hPc : ContinuousOn P (Icc α β) := by
    change ContinuousOn (fun t : ℝ => (X mid t : ℂ) + I * (t : ℂ)) (Icc α β)
    have hA : ContinuousOn (fun t : ℝ => (X mid t : ℂ)) (Icc α β) :=
      continuous_ofReal.continuousOn.comp (hX mid) (mapsTo_univ _ _)
    have hB : ContinuousOn (fun t : ℝ => (t : ℂ)) (Icc α β) := continuous_ofReal.continuousOn
    exact hA.add (continuousOn_const.mul hB)
  have hIndex : mid=i.succ.castSucc := Fin.ext rfl
  have hMapW : MapsTo P (Icc α β) (physicalClosedHorizontalStripFace X α β i.castSucc) := by
    intro t ht
    have hl := hO t ht (show i.castSucc.castSucc < i.castSucc.succ from by
      change i.val < i.val+1
      omega)
    change (P t).im∈Icc α β ∧ (P t).re∈Icc (X i.castSucc.castSucc (P t).im) (X mid (P t).im)
    rw [show (P t).re = X mid t from cartPoint_re _ _, show (P t).im = t from cartPoint_im _ _]
    exact ⟨ht,hl.le,le_rfl⟩
  have hMapE : MapsTo P (Icc α β) (physicalClosedHorizontalStripFace X α β i.succ) := by
    intro t ht
    have hr := hO t ht (show i.succ.castSucc < i.succ.succ from by
      change i.val+1 < i.val+1+1
      omega)
    change (P t).im∈Icc α β ∧ (P t).re∈Icc (X i.succ.castSucc (P t).im) (X i.succ.succ (P t).im)
    rw [show (P t).re = X mid t from cartPoint_re _ _, show (P t).im = t from cartPoint_im _ _,hIndex]
    exact ⟨ht,le_rfl,hr.le⟩
  have hDen : ContinuousOn (fun t : ℝ => P t-pole) (Icc α β) :=
    hPc.sub continuousOn_const
  have hNZ : ∀ t∈Icc α β, P t-pole≠0 := fun t ht => sub_ne_zero.mpr (hMiss t ht)
  have hw : ContinuousOn (fun t => FW (P t)) (Icc α β) :=
    (hW.comp hPc hMapW).div hDen hNZ
  have he : ContinuousOn (fun t => FE (P t)) (Icc α β) :=
    (hE.comp hPc hMapE).div hDen hNZ
  have hVel : ContinuousOn (fun t : ℝ => (X₁ mid t:ℂ)+I) (Icc α β) :=
    (continuous_ofReal.continuousOn.comp hJet (mapsTo_univ _ _)).add continuousOn_const
  have hPCart (t : ℝ) : P t = (X mid t:ℂ)+(t:ℂ)*I := by
    change (X mid t:ℂ)+I*(t:ℂ) = _
    ring
  have hDiff : ContinuousOn (fun t : ℝ => ((X₁ mid t:ℂ)+I) *
      (FW ((X mid t:ℂ)+(t:ℂ)*I) - FE ((X mid t:ℂ)+(t:ℂ)*I))) (Icc α β) := by
    refine (hVel.mul (hw.sub he)).congr ?_
    intro t _
    simp only [Pi.mul_apply, Pi.sub_apply, hPCart]
  have hWprod : ContinuousOn (fun t : ℝ => ((X₁ mid t:ℂ)+I)*
      FW ((X mid t:ℂ)+(t:ℂ)*I)) (Icc α β) := by
    refine (hVel.mul hw).congr ?_
    intro t _
    simp only [Pi.mul_apply, hPCart]
  have hEprod : ContinuousOn (fun t : ℝ => ((X₁ mid t:ℂ)+I)*
      FE ((X mid t:ℂ)+(t:ℂ)*I)) (Icc α β) := by
    refine (hVel.mul he).congr ?_
    intro t _
    simp only [Pi.mul_apply, hPCart]
  exact ⟨hDiff,hWprod.intervalIntegrable_of_Icc hαβ,hEprod.intervalIntegrable_of_Icc hαβ⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_sorted_native_edge_weighted_integrability
