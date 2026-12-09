import Nuttall.LimitTwoFirstModeWeights

/-! The two bounds of (5.4) for the concrete finite sum Q⁺.
The identification of the Wronskian in (5.3) and its signed
small-Y part are separate analytic steps. -/
namespace Nuttall.LimitTwo
open scoped BigOperators

noncomputable def firstModePositiveLog (n k : ℕ) (u : ℝ) : ℝ :=
  Real.log (Real.exp (-u)*firstModeWeightTotal n k u)

theorem firstModeWeightTotal_ratio_and_tilt (n k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (huN : u ≤ (n+1 : ℝ)/2) :
    let D : ℝ := n+k+1
    let x := fun j : Fin (n+1) => (j.val:ℝ)
    let p := firstModeWeightProb n k u
    let m := finiteMean p x
    firstModeWeightTotal n (k+1) u / firstModeWeightTotal n k u = 1-m/D ∧
      firstModeWeightProb n (k+1) u = tiltedWeights p x D := by
  dsimp only
  let D : ℝ := n+k+1
  let x (j : Fin (n+1)) := (j.val:ℝ)
  let p := firstModeWeightProb n k u
  let m := finiteMean p x
  let Z := firstModeWeightTotal n k u
  have hZ : 0 < Z := firstModeWeightTotal_pos n k hu
  have hD : 0 < D := by dsimp [D]; positivity
  have hm : m ≤ u := (firstModeWeight_mean_variance_le n k hu).1
  have hmD : m < D := by dsimp [D]; linarith
  have hDm := sub_pos.mpr hmD
  have ha (j : Fin (n+1)) : firstModeWeight n (k+1) u j =
      (Z*(D-m)/D) * tiltedWeights p x D j := by
    rw [firstModeWeight_next, tiltedWeights]
    change _ = _ * ((firstModeWeight n k u j / Z) * (D-x j)/(D-m))
    change firstModeWeight n k u j * ((D-x j)/D) = _
    field_simp [hZ.ne', hD.ne', hDm.ne']
  have hZnext : firstModeWeightTotal n (k+1) u = Z*(D-m)/D := by
    unfold firstModeWeightTotal
    simp_rw [ha, ← Finset.mul_sum, tiltedWeights_sum p x D (firstModeWeightProb_sum n k hu) hmD, mul_one]
  change firstModeWeightTotal n (k+1) u / Z = 1-m/D ∧ _ = tiltedWeights p x D
  refine ⟨?_, ?_⟩
  · rw [hZnext]
    field_simp [hZ.ne', hD.ne']
  · funext j
    rw [firstModeWeightProb, ha, hZnext]
    exact mul_div_cancel_left₀ _ (div_pos (mul_pos hZ hDm) hD).ne'

private theorem firstModePositiveLog_step (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    firstModePositiveLog n (k+1) u - firstModePositiveLog n k u =
      Real.log (firstModeWeightTotal n (k+1) u / firstModeWeightTotal n k u) := by
  have ha := (firstModeWeightTotal_pos n (k+1) hu).ne'
  have hb := (firstModeWeightTotal_pos n k hu).ne'
  unfold firstModePositiveLog
  rw [Real.log_mul (Real.exp_pos _).ne' ha, Real.log_mul (Real.exp_pos _).ne' hb,
    Real.log_div ha hb]
  ring

theorem firstModePositiveLog_finite_differences (n k : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (huN : u ≤ (n+1 : ℝ)/2) :
    let F (i : ℕ) := firstModePositiveLog n i u
    |F (k+1)-F k| ≤ 2*u/(n+1 : ℝ) ∧
      0 ≤ (F (k+2)-F (k+1))-(F (k+1)-F k) ∧
      (F (k+2)-F (k+1))-(F (k+1)-F k) ≤ 6*u/(n+1 : ℝ)^2 := by
  dsimp only
  let D : ℝ := n+k+1
  let x (j : Fin (n+1)) := (j.val:ℝ)
  let p := firstModeWeightProb n k u
  let m := finiteMean p x
  let v := finiteVariance p x
  have hD : (n+1 : ℝ) ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ⟨hm,hv⟩ := firstModeWeight_mean_variance_le n k hu
  have hm' : m ≤ u := hm
  have hv' : v ≤ u := hv
  have hmD : m < D := by linarith
  have hw (i : Fin (n+1)) : 0 ≤ p i :=
    div_nonneg (firstModeWeight_nonneg n k hu i) (firstModeWeightTotal_pos n k hu).le
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)
  have hv0 : 0 ≤ v := finiteVariance_nonneg p x hw
  obtain ⟨hR,hp⟩ := firstModeWeightTotal_ratio_and_tilt n k hu huN
  obtain ⟨hS,_⟩ := firstModeWeightTotal_ratio_and_tilt n (k+1) hu huN
  have hDp : (n:ℝ)+↑(k+1)+1 = D+1 := by dsimp [D]; push_cast; ring
  change firstModeWeightTotal n (k+1) u / firstModeWeightTotal n k u = 1-m/D at hR
  change firstModeWeightProb n (k+1) u = tiltedWeights p x D at hp
  change firstModeWeightTotal n (k+1+1) u / firstModeWeightTotal n (k+1) u =
    1-finiteMean (firstModeWeightProb n (k+1) u) x / ((n:ℝ)+↑(k+1)+1) at hS
  rw [hDp, hp, tiltedWeights_mean_eq p x D (firstModeWeightProb_sum n k hu) hmD] at hS
  rw [show k+2 = k+1+1 by omega, firstModePositiveLog_step n (k+1) hu,
    firstModePositiveLog_step n k hu, hR, hS]
  exact discrete_tilt_log_bounds (by positivity) hD hu huN hm0 hm' hv0 hv'

#print axioms firstModeWeightTotal_ratio_and_tilt
#print axioms firstModePositiveLog_finite_differences
end Nuttall.LimitTwo
