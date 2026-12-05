import Nuttall.MomentSchurCauchyIdentity
import Nuttall.MomentSchurOmittedRectangle
import Mathlib.Tactic.Positivity

namespace Nuttall

open scoped BigOperators

set_option maxHeartbeats 1500000

/-- Subtracting finitely many terms from an absolutely convergent
complex sum leaves at most the sum of any pointwise positive
majorant on the omitted terms. -/
theorem cauchy_complement_norm_le {ι : Type*} (s : Finset ι)
    (f : ι → ℂ) (A : ι → ℝ) {a d : ℝ} {S : ℂ}
    (hf : HasSum f S) (hA : HasSum A a) (hA0 : ∀ i, 0≤A i)
    (hd : 0≤d) (h : ∀ i ∉ s, ‖f i‖ ≤ d*A i) :
    ‖S-∑ i ∈ s, f i‖ ≤ d*a := by
  classical
  let T := {i : ι // i ∉ s}
  let fT : T → ℂ := fun i => f i.val
  let AT : T → ℝ := fun i => A i.val
  let BT : T → ℝ := fun i => d*AT i
  have hA' : Summable AT := hA.summable.subtype (fun i => i ∉ s)
  have hB : Summable BT := hA'.mul_left d
  have hterm (i : T) : ‖fT i‖ ≤ BT i := h i.val i.property
  have hn : Summable (fun i : T => ‖fT i‖) :=
    hB.of_nonneg_of_le (fun i : T => norm_nonneg (fT i)) hterm
  have E₀ : (∑ i ∈ s, f i)+(∑' i : T, fT i) = S :=
    (hf.summable.sum_add_tsum_compl (s:=s)).trans hf.tsum_eq
  have E : S-∑ i ∈ s, f i = ∑' i : T, fT i :=
    sub_eq_iff_eq_add'.mpr E₀.symm
  have EA : (∑ i ∈ s, A i)+(∑' i : T, AT i) = a :=
    (hA.summable.sum_add_tsum_compl (s:=s)).trans hA.tsum_eq
  have HB : (∑' i : T, BT i) = d*(∑' i : T, AT i) := by
    exact tsum_mul_left
  rw [E]
  calc
    _ ≤ ∑' i : T, ‖fT i‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i : T, BT i := hn.tsum_le_tsum hterm hB
    _ = d*(∑' i : T, AT i) := HB
    _ ≤ d*a := by
      apply mul_le_mul_of_nonneg_left _ hd
      exact (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hA0 i)).trans_eq EA

/-- The Cauchy tail outside a rectangle picks up a factor v^(-r-1).
Here the comparison product can already be the actual modulus
Cauchy sum, not a bound for one finite partial sum. -/
theorem schurCauchy_omitted_rectangle_norm_le_rows {n m L r : ℕ}
    (hn : n≤L+1) (x : Fin n → ℂ) (y : Fin m → ℂ)
    {v : ℝ} (hv : 1≤v)
    (hxy : ∀ i j, ‖x i*y j‖<1)
    (habs : ∀ i j, ‖x i‖*(v*‖y j‖)<1)
    (s : Finset {μ : Fin (L+1) → ℕ // Antitone μ})
    (hs : ∀ μ, μ∈s ↔ ∀ i, μ.val i≤r) :
    ‖(∏ p : Fin n × Fin m, (1-x p.1*y p.2)⁻¹) -
        ∑ μ ∈ s, schurTableauPolynomial μ.val x * schurTableauPolynomial μ.val y‖ ≤
      (v^(r+1))⁻¹ * (∏ p : Fin n × Fin m, (1-‖x p.1‖*(v*‖y p.2‖))⁻¹) := by
  let f (μ : {μ : Fin (L+1) → ℕ // Antitone μ}) :=
    schurTableauPolynomial μ.val x * schurTableauPolynomial μ.val y
  let A (μ : {μ : Fin (L+1) → ℕ // Antitone μ}) :=
    schurTableauPolynomial μ.val (fun i => ‖x i‖) *
      schurTableauPolynomial μ.val (fun j => v*‖y j‖)
  have hv0 : 0≤v := zero_le_one.trans hv
  have hA : HasSum A (∏ p : Fin n × Fin m, (1-‖x p.1‖*(v*‖y p.2‖))⁻¹) := by
    apply schurCauchy_hasSum_rows hn
    intro i j
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact habs i j
  have hA0 (μ : {μ : Fin (L+1) → ℕ // Antitone μ}) : 0≤A μ :=
    mul_nonneg (schurTableauPolynomial_nonneg μ.val _ fun _ => norm_nonneg _)
      (schurTableauPolynomial_nonneg μ.val _ fun _ => mul_nonneg hv0 (norm_nonneg _))
  apply cauchy_complement_norm_le (s:=s) f A (a:=∏ p : Fin n × Fin m,
    (1-‖x p.1‖*(v*‖y p.2‖))⁻¹) (d:=(v^(r+1))⁻¹)
    (schurCauchy_hasSum_rows hn x y hxy) hA hA0 (by positivity)
  intro μ hμ
  have Hd := schur_degree_ge_of_omitted_rectangle μ.val (fun H => hμ ((hs μ).mpr H))
  have H := mul_le_mul
    (schurTableauPolynomial_norm_le μ.val x) (schurTableauPolynomial_norm_le μ.val y)
    (norm_nonneg _) (schurTableauPolynomial_nonneg μ.val _ fun _ => norm_nonneg _)
  dsimp only [f]
  rw [norm_mul]
  refine H.trans ?_
  dsimp only [A]
  rw [schurTableauPolynomial_scale]
  have hratio : 1≤(v^(r+1))⁻¹*v^(∑ i, μ.val i) := by
    have Hpow := pow_le_pow_right₀ hv Hd
    exact (le_inv_mul_iff₀ (by positivity)).mpr (by simpa only [mul_one] using Hpow)
  have hx₀ : 0 ≤ schurTableauPolynomial μ.val (fun i => ‖x i‖) :=
    schurTableauPolynomial_nonneg μ.val _ (fun i => norm_nonneg (x i))
  have hy₀ : 0 ≤ schurTableauPolynomial μ.val (fun j => ‖y j‖) :=
    schurTableauPolynomial_nonneg μ.val _ (fun j => norm_nonneg (y j))
  have Hnonneg := mul_nonneg hx₀ hy₀
  simpa only [mul_assoc,mul_left_comm,mul_comm,one_mul] using
    mul_le_mul_of_nonneg_right hratio Hnonneg

#print axioms cauchy_complement_norm_le
#print axioms schurCauchy_omitted_rectangle_norm_le_rows

end Nuttall
