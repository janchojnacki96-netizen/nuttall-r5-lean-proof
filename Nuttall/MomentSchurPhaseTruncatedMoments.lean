import Nuttall.MomentSchurPhaseGeometricMoments
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

namespace Nuttall

open scoped BigOperators

/-- Truncating a nonnegative law to an initial segment can only
decrease the normalized expectation of an increasing statistic.
The statement avoids division, so it remains valid at zero mass. -/
theorem phase_truncated_moment_le {w F : ℕ → ℝ} {M : ℝ} (K : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hF : Monotone F) (hF₀ : ∀ i, 0 ≤ F i)
    (hW : HasSum w 1) (hM : HasSum (fun i => w i*F i) M) :
    (∑ i ∈ Finset.range (K+1), w i*F i) ≤
      (∑ i ∈ Finset.range (K+1), w i)*M := by
  let S := Finset.range (K+1)
  let A : ℝ := ∑ i ∈ S, w i
  let B : ℝ := ∑ i ∈ S, w i*F i
  let T := {i : ℕ // i ∉ S}
  let C : ℝ := ∑' i : T, w i.val
  let D : ℝ := ∑' i : T, w i.val * F i.val
  change B ≤ A*M
  have ha : 0 ≤ A := Finset.sum_nonneg fun i _ => hw i
  have hc : 0 ≤ C := tsum_nonneg fun i : T => hw i.val
  have hAC : A+C=1 := (hW.summable.sum_add_tsum_compl (s:=S)).trans hW.tsum_eq
  have hBD : B+D=M := (hM.summable.sum_add_tsum_compl (s:=S)).trans hM.tsum_eq
  have hB : B ≤ A*F K := by
    unfold B A
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have H := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact mul_le_mul_of_nonneg_left (hF H) (hw i)
  have hC : C*F K ≤ D := by
    unfold C D
    rw [← tsum_mul_right]
    have hC' : Summable (fun i : T => w i.val) := hW.summable.subtype (fun i => i∉S)
    have hD' : Summable (fun i : T => w i.val*F i.val) :=
      hM.summable.subtype (fun i => i∉S)
    apply (hC'.mul_right (F K)).tsum_le_tsum _ hD'
    intro i
    have H : K ≤ i.val :=
      Nat.le_of_lt (lt_of_not_ge (fun h => i.property
        (Finset.mem_range.mpr (Nat.lt_succ_of_le h))))
    exact mul_le_mul_of_nonneg_left (hF H) (hw i.val)
  have H := (mul_le_mul_of_nonneg_right hB hc).trans
    (by simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left hC ha)
  calc
    B = B*(A+C) := by rw [hAC,mul_one]
    _ ≤ A*(B+D) := by linarith only [H, mul_add B A C, mul_add A B D, mul_comm A B]
    _ = A*M := by rw [hBD]

theorem schurGeometricMass_partial_mean_le {q : ℝ} (hq : 0≤q) (hq' : q<1) (K : ℕ) :
    (∑ i ∈ Finset.range (K+1), schurGeometricMass q i * (i:ℝ)) ≤
      (∑ i ∈ Finset.range (K+1), schurGeometricMass q i)*(q/(1-q)) := by
  apply phase_truncated_moment_le K
  · intro i
    exact mul_nonneg (sub_nonneg.mpr hq'.le) (pow_nonneg hq _)
  · intro i j h
    exact_mod_cast h
  · exact fun i => Nat.cast_nonneg i
  · exact schurGeometricMass_hasSum hq hq'
  · exact schurGeometricMass_mean_hasSum hq hq'

theorem schurGeometricMass_partial_second_le {q : ℝ} (hq : 0≤q) (hq' : q<1) (K : ℕ) :
    (∑ i ∈ Finset.range (K+1), schurGeometricMass q i * (i:ℝ)^2) ≤
      (∑ i ∈ Finset.range (K+1), schurGeometricMass q i)*(q*(1+q)/(1-q)^2) := by
  apply phase_truncated_moment_le K
  · intro i
    exact mul_nonneg (sub_nonneg.mpr hq'.le) (pow_nonneg hq _)
  · intro i j h
    exact pow_le_pow_left₀ (Nat.cast_nonneg i) (by exact_mod_cast h) 2
  · exact fun i => sq_nonneg (i:ℝ)
  · exact schurGeometricMass_hasSum hq hq'
  · exact schurGeometricMass_second_hasSum hq hq'

#print axioms phase_truncated_moment_le
#print axioms schurGeometricMass_partial_mean_le
#print axioms schurGeometricMass_partial_second_le

end Nuttall
