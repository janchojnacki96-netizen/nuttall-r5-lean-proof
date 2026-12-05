import Nuttall.MomentSchurPhaseFiberPartition
import Nuttall.MomentSchurPhaseTableauSwap

namespace Nuttall

open scoped BigOperators Classical

/-- After summing the exact independent-row variance bound over
all disjoint skeleton fibers, it bounds the actual finite law of
semistandard tableaux of any fixed straight shape. -/
theorem schurPhase_fillings_variance {n m k : ℕ} {shape : Fin n → ℕ}
    (hs : Antitone shape) (hk : k+1<m) (y : Fin m → ℝ)
    (hy₀ : ∀ a, 0≤y a) (hy : y ⟨k,by omega⟩=y ⟨k+1,hk⟩) :
    let T := SchurPhaseFillings shape m
    let W (F : T) : ℝ := ∏ p, y (F.val p)
    let D (F : T) : ℝ := (schurCountLetter F.val k:ℝ)-(schurCountLetter F.val (k+1):ℝ)
    let Z (F : T) : ℝ := (schurCountLetter F.val k:ℝ)+(schurCountLetter F.val (k+1):ℝ)
    (∑ F : T, W F*(D F)^2) ≤ ∑ F : T, W F*((Z F)^2+2*Z F)/3 := by
  dsimp only
  let T := SchurPhaseFillings shape m
  let W (F : T) : ℝ := ∏ p, y (F.val p)
  let D (F : T) : ℝ := (schurCountLetter F.val k:ℝ)-(schurCountLetter F.val (k+1):ℝ)
  let Z (F : T) : ℝ := (schurCountLetter F.val k:ℝ)+(schurCountLetter F.val (k+1):ℝ)
  let B (F : T) : ℝ := ((Z F)^2+2*Z F)/3
  change (∑ F : T, W F*(D F)^2) ≤ ∑ F : T, W F*((Z F)^2+2*Z F)/3
  simp_rw [mul_div_assoc]
  change (∑ F : T, W F*(D F)^2) ≤ ∑ F : T, W F*B F
  let g : T → SchurCell shape → Option (Fin m) := schurPhaseFiberSkeleton k
  rw [← Fintype.sum_fiberwise g (fun F => W F*(D F)^2),
      ← Fintype.sum_fiberwise g (fun F => W F*B F)]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : ∃ F : T, g F=b
  · obtain ⟨F,rfl⟩ := hb
    let U := ∀ i : Fin n, Fin ((schurFreeAdjacentRow F.val k i).card+1)
    let e : U ≃ {G : T // g G=g F} :=
      (schurAdjacentFiberEquivCuts hs F.property hk).trans (schurPhaseSkeletonFiberEquiv k F).symm
    rw [← Fintype.sum_equiv e (fun u => W (e u).val * (D (e u).val)^2) _ (fun _ => rfl),
      ← Fintype.sum_equiv e (fun u => W (e u).val * B (e u).val) _ (fun _ => rfl)]
    have hZ (u : U) : Z (e u).val=Z F := by
      unfold Z
      exact_mod_cast schurAdjacentFiber_count_total_eq (schurAdjacentFiberEquivCuts hs F.property hk u)
    simp_rw [show ∀ u : U, B (e u).val=B F from fun u => by simp only [B,hZ u],
      ← Finset.sum_mul]
    exact schurAdjacentFiber_weighted_variance hs F.property hk y hy₀ hy
  · letI : IsEmpty {F : T // g F=b} := ⟨fun F => hb ⟨F.val,F.property⟩⟩
    simp

#print axioms schurPhase_fillings_variance

end Nuttall
