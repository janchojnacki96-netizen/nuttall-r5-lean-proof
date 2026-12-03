import Nuttall.WitnessMachinPi
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp

namespace Nuttall

open scoped BigOperators
open private witnessArctanApprox from Nuttall.WitnessMachinPi

/-- Each signed arctangent term is rounded down directly by integer
division. This avoids summing rationals with large distinct denominators. -/
def witnessArctanGrid (D : ℤ) (q n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n,
    (D*(-1:ℤ)^j)/((q^(2*j+1)*(2*j+1):ℕ):ℤ)

def witnessPiGrid (D : ℤ) (n : ℕ) : ℤ :=
  16*witnessArctanGrid D 5 n-4*witnessArctanGrid D 239 n

private theorem abs_cast_ediv_error (a d : ℤ) (hd : 0 < d) :
    |((a/d:ℤ):ℝ)-(a:ℝ)/(d:ℝ)| ≤ 1 := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm : 0 ≤ ((a%d:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a hd.ne'
  have hm' : ((a%d:ℤ):ℝ) < (d:ℝ) := by exact_mod_cast Int.emod_lt_of_pos a hd
  have hdiv : ((a/d:ℤ):ℝ)*(d:ℝ)+((a%d:ℤ):ℝ) = (a:ℝ) := by
    exact_mod_cast Int.ediv_mul_add_emod a d
  have H : ((a/d:ℤ):ℝ)-(a:ℝ)/(d:ℝ) = -((a%d:ℤ):ℝ)/(d:ℝ) := by
    field_simp [hdR.ne']
    linarith only [hdiv]
  rw [H,abs_div,abs_neg,abs_of_nonneg hm,abs_of_pos hdR]
  exact (div_le_iff₀ hdR).mpr (by simpa using hm'.le)

private theorem abs_witnessArctanGrid_error {D : ℤ} (hD : 0 < D)
    {q : ℕ} (hq : 0 < q) (n : ℕ) :
    |(witnessArctanGrid D q n:ℝ)/(D:ℝ) -
        (witnessArctanApprox (1/(q:ℚ)) n:ℝ)| ≤ (n:ℝ)/(D:ℝ) := by
  have hDR : 0 < (D:ℝ) := by exact_mod_cast hD
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  let a (j : ℕ) := D*(-1:ℤ)^j
  let d (j : ℕ) : ℤ := ((q^(2*j+1)*(2*j+1):ℕ):ℤ)
  let r (j : ℕ) : ℝ := ((a j/d j:ℤ):ℝ)/(D:ℝ)
  let s (j : ℕ) : ℝ := (-1:ℝ)^j*(1/(q:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ)
  have he (j : ℕ) : (a j:ℝ)/(d j:ℝ) = (D:ℝ)*s j := by
    dsimp [a,d,s]
    push_cast
    rw [one_div_pow,mul_one_div,div_div]
    ring
  have hdiff (j : ℕ) : |r j-s j| ≤ 1/(D:ℝ) := by
    have hd : 0 < d j := by dsimp [d]; positivity
    have H := abs_cast_ediv_error (a j) (d j) hd
    rw [he] at H
    have e : r j-s j = (((a j/d j:ℤ):ℝ)-(D:ℝ)*s j)/(D:ℝ) := by
      dsimp [r]
      field_simp [hDR.ne'] <;> ring
    rw [e,abs_div,abs_of_pos hDR]
    exact div_le_div_of_nonneg_right H hDR.le
  have hr : (witnessArctanGrid D q n:ℝ)/(D:ℝ) = ∑ j ∈ Finset.range n, r j := by
    unfold witnessArctanGrid
    rw [Int.cast_sum,Finset.sum_div]
  have hs : (witnessArctanApprox (1/(q:ℚ)) n:ℝ) = ∑ j ∈ Finset.range n,s j := by
    unfold witnessArctanApprox
    push_cast
    simp [s]
  rw [hr,hs,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range n, |r j-s j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _j ∈ Finset.range n, 1/(D:ℝ) := Finset.sum_le_sum fun j _ => hdiff j
    _ = _ := by simp [div_eq_mul_inv]

/-- Both the rounding and truncation of the rational pi generator are
accounted for. The output is an integer on a freely chosen grid D. -/
theorem abs_witnessPiGrid_error {D : ℤ} (hD : 0 < D) (n : ℕ) :
    |Real.pi-(witnessPiGrid D n:ℝ)/(D:ℝ)| ≤
      (2:ℝ)^(3-4*(n:ℤ))+20*(n:ℝ)/(D:ℝ) := by
  have hMachin := abs_witnessMachinPi_error n
  have h5 := abs_witnessArctanGrid_error hD (q:=5) (by decide) n
  have h239 := abs_witnessArctanGrid_error hD (q:=239) (by decide) n
  have hG : |(witnessPiGrid D n:ℝ)/(D:ℝ)-(witnessMachinPi n:ℝ)| ≤
      20*(n:ℝ)/(D:ℝ) := by
    rw [witnessPiGrid,witnessMachinPi]
    push_cast
    have e :
        (16*(witnessArctanGrid D 5 n:ℝ)-4*(witnessArctanGrid D 239 n:ℝ))/(D:ℝ)-
          (16*(witnessArctanApprox (1/5) n:ℝ)-4*(witnessArctanApprox (1/239) n:ℝ)) =
        16*((witnessArctanGrid D 5 n:ℝ)/(D:ℝ)-(witnessArctanApprox (1/5) n:ℝ))-
          4*((witnessArctanGrid D 239 n:ℝ)/(D:ℝ)-(witnessArctanApprox (1/239) n:ℝ)) := by ring
    rw [e]
    calc
      _ ≤ |16*((witnessArctanGrid D 5 n:ℝ)/(D:ℝ)-(witnessArctanApprox (1/5) n:ℝ))|+
          |4*((witnessArctanGrid D 239 n:ℝ)/(D:ℝ)-(witnessArctanApprox (1/239) n:ℝ))| := by
        simpa using abs_sub_le
          (16*((witnessArctanGrid D 5 n:ℝ)/(D:ℝ)-(witnessArctanApprox (1/5) n:ℝ))) (0:ℝ)
          (4*((witnessArctanGrid D 239 n:ℝ)/(D:ℝ)-(witnessArctanApprox (1/239) n:ℝ)))
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤16),abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
        nlinarith only [h5,h239,show 20*(n:ℝ)/(D:ℝ)=20*((n:ℝ)/(D:ℝ)) by ring]
  exact (abs_sub_le _ (witnessMachinPi n:ℝ) _).trans (add_le_add hMachin (by rwa [abs_sub_comm]))

#print axioms abs_witnessPiGrid_error

end Nuttall
