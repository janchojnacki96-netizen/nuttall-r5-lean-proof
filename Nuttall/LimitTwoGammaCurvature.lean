import Nuttall.LimitTwoGammaPositivePart
import Nuttall.LimitTwoGammaVandermondeIntegral

open MeasureTheory Set
open scoped BigOperators

namespace Nuttall.LimitTwo

noncomputable section

variable {ι : Type*}

/-- Gamma integral with a designated set of factors, all at the same base power. -/
def subsetGamma (B : ℝ) (s : Finset ι) (v : ι → ℝ) (n : ℕ) : ℝ :=
  polyGammaIntegral B (∏ i ∈ s, (Polynomial.X - Polynomial.C (v i))) n

private theorem subsetGamma_reindex (B : ℝ) (s : Finset ι) (v : ι → ℝ) (n : ℕ) :
    subsetGamma B s v n =
      polyGammaIntegral B (nodePolynomial (fun j => v ((Fintype.equivFin ↥s).symm j))) n := by
  unfold subsetGamma nodePolynomial
  congr 1
  rw [← Finset.prod_coe_sort]
  exact ((Fintype.equivFin ↥s).symm.prod_comp
    (fun i : ↥s => (Polynomial.X - Polynomial.C (v i)))).symm

variable [DecidableEq ι]

theorem subsetGamma_insert {B : ℝ} (hB : 0 ≤ B) (s : Finset ι)
    {j : ι} (hj : j ∉ s) (v : ι → ℝ) (n : ℕ) :
    subsetGamma B (insert j s) v n = subsetGamma B s v (n+1) - v j * subsetGamma B s v n := by
  unfold subsetGamma polyGammaIntegral
  rw [Finset.prod_insert hj, ← integral_const_mul, ← integral_sub (polyGamma_integrable _ _ hB)
    ((polyGamma_integrable _ _ hB).const_mul _)]
  congr 1
  funext y
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, pow_succ]
  ring

omit [DecidableEq ι] in
private theorem subsetGamma_pos {B : ℝ} (hB : 0 ≤ B) (s : Finset ι) (v : ι → ℝ)
    (hvB : ∀ i ∈ s, v i ≤ B) (n : ℕ) : 0 < subsetGamma B s v n := by
  rw [subsetGamma_reindex]
  exact polyGammaIntegral_pos_of_nodes_le _ hB (fun i => hvB _ ((Fintype.equivFin ↥s).symm i).2) n

omit [DecidableEq ι] in
private theorem subsetGamma_tail_mul_le {B : ℝ} (hB : 0 ≤ B) (s : Finset ι) (v : ι → ℝ)
    (hvB : ∀ i ∈ s, v i ≤ B) (n : ℕ) :
    (n+1 : ℝ)*subsetGamma B s v n ≤ subsetGamma B s v (n+1) := by
  simp_rw [subsetGamma_reindex]
  exact polyGammaInverseMoment_mul_le _ hB (fun i => hvB _ ((Fintype.equivFin ↥s).symm i).2) n

theorem subsetGamma_tail_insert_lower {B : ℝ} (hB : 0 ≤ B) (s : Finset ι)
    {j : ι} (hj : j ∉ s) (v : ι → ℝ) (hvB : ∀ i ∈ insert j s, v i ≤ B) (n : ℕ) :
    ((n+1 : ℝ)-B)*subsetGamma B s v n ≤ subsetGamma B (insert j s) v n := by
  have H i (hi : i ∈ s) := hvB i (Finset.mem_insert_of_mem hi)
  have J := hvB j (Finset.mem_insert_self _ _)
  rw [subsetGamma_insert hB s hj]
  nlinarith [subsetGamma_tail_mul_le hB s v H n,
    mul_nonneg (sub_nonneg.mpr J) (subsetGamma_pos hB s v H n).le]

omit [DecidableEq ι] in
theorem subsetGamma_full_sandwich {B : ℝ} (hB : 0 ≤ B) (s : Finset ι) (v : ι → ℝ)
    (hv0 : ∀ i ∈ s, 0 ≤ v i) (hvB : ∀ i ∈ s, v i ≤ B) (n : ℕ)
    (hcut : B ≤ ((n+s.card+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    subsetGamma B s v n / 2 ≤ subsetGamma 0 s v n ∧
      subsetGamma 0 s v n ≤ 3 * subsetGamma B s v n / 2 := by
  simp_rw [subsetGamma_reindex]
  have hcut' : B ≤ ((n+Fintype.card ↥s+1 : ℕ):ℝ)/4 * Real.exp (-2) := by simpa using hcut
  have E := abs_polyGammaSmall_le_half (fun j => v ((Fintype.equivFin ↥s).symm j)) hB
    (fun i => hv0 _ ((Fintype.equivFin ↥s).symm i).2)
    (fun i => hvB _ ((Fintype.equivFin ↥s).symm i).2) n hcut'
  rw [polyGammaIntegral_split _ _ hB]
  obtain ⟨hl, hu⟩ := abs_le.mp E
  constructor <;> linarith


/-- Differentiate the common shift exactly, without differentiating under an improper integral. -/
theorem subsetGamma_shift_hasDerivAt {B : ℝ} (hB : 0 ≤ B) (s : Finset ι) (v : ι → ℝ)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (fun h => subsetGamma B s (fun i => v i + h) n)
      (-(∑ j ∈ s, subsetGamma B (s.erase j) (fun i => v i + x) n)) x := by
  induction s using Finset.induction_on generalizing n with
  | empty => simpa [subsetGamma] using
      (hasDerivAt_const x (polyGammaIntegral B (1 : Polynomial ℝ) n))
  | @insert j s hj ih =>
    simp_rw [subsetGamma_insert hB s hj]
    convert (ih (n+1)).sub (((hasDerivAt_id x).const_add (v j)).mul (ih n)) using 1
    · rfl
    rw [Finset.sum_insert hj, Finset.erase_insert hj]
    have H (i : ι) (hi : i ∈ s) :
        subsetGamma B ((insert j s).erase i) (fun k => v k + x) n =
          subsetGamma B (s.erase i) (fun k => v k + x) (n+1) -
            (v j+x) * subsetGamma B (s.erase i) (fun k => v k + x) n := by
      rw [Finset.erase_insert_of_ne (show j ≠ i by rintro rfl; exact hj hi),
        subsetGamma_insert hB _ (fun h => hj (Finset.mem_of_mem_erase h))]
    rw [Finset.sum_congr rfl H, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [id_eq, one_mul]
    ring

theorem subsetGamma_shift_deriv_hasDerivAt {B : ℝ} (hB : 0 ≤ B) (s : Finset ι) (v : ι → ℝ)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (fun h => subsetGamma B s (fun i => v i+h) n))
      (∑ j ∈ s, ∑ i ∈ s.erase j, subsetGamma B ((s.erase j).erase i) (fun k => v k+x) n) x := by
  conv in (deriv _) => ext y; rw [(subsetGamma_shift_hasDerivAt hB s v n y).deriv]
  convert (HasDerivAt.fun_sum
    (fun j (_ : j ∈ s) => subsetGamma_shift_hasDerivAt hB (s.erase j) v n x)).neg using 1
  simp only [Finset.sum_neg_distrib, neg_neg]

private theorem subsetGamma_tail_erase_lower {B : ℝ} (hB : 0 ≤ B) (s : Finset ι)
    {j : ι} (hj : j ∈ s) (v : ι → ℝ) (hvB : ∀ i ∈ s, v i ≤ B) (n : ℕ) :
    ((n+1 : ℝ)-B)*subsetGamma B (s.erase j) v n ≤ subsetGamma B s v n := by
  have E := Finset.insert_erase hj
  simpa only [E] using subsetGamma_tail_insert_lower hB (s.erase j)
    (Finset.notMem_erase j s) v (by simpa only [E] using hvB) n

private theorem subsetGamma_log_formula {f : ℝ → ℝ} {a b : ℝ}
    (h : HasDerivAt f a 0) (hh : HasDerivAt (deriv f) b 0) (h0 : 0 < f 0)
    (hf : ∀ x, DifferentiableAt ℝ f x) :
    deriv (deriv (fun x => Real.log (f x))) 0 = b/f 0 - (a/f 0)^2 := by
  have H := (hh.div h h0.ne').deriv
  have E : deriv (fun x => Real.log (f x)) =ᶠ[nhds 0] fun x => deriv f x / f x := by
    filter_upwards [h.continuousAt.eventually_ne h0.ne'] with x hx
    exact ((hf x).hasDerivAt.log hx).deriv
  rw [E.deriv_eq]
  change deriv (deriv f / f) 0 = _
  rw [H, h.deriv]
  field_simp

/-- Uniform relative bounds for the one- and two-factor deletion sums
in the exact common-shift derivatives. The estimates retain their signs. -/
theorem subsetGamma_derivative_sums {B : ℝ} (hB : 0 ≤ B) (s : Finset ι)
    (v : ι → ℝ) (hv0 : ∀ i ∈ s, 0 ≤ v i) (hvB : ∀ i ∈ s, v i ≤ B) (n : ℕ)
    (hgap : B < (n+1 : ℝ))
    (hcut : ∀ t ⊆ s, s.card ≤ t.card+2 →
      B ≤ ((n+t.card+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    let A := subsetGamma 0 s v n
    let a := ∑ j ∈ s, subsetGamma 0 (s.erase j) v n
    let b := ∑ j ∈ s, ∑ i ∈ s.erase j, subsetGamma 0 ((s.erase j).erase i) v n
    0 < A ∧ 0 ≤ a ∧ 0 ≤ b ∧
      a ≤ (3*(s.card:ℝ)/((n+1:ℝ)-B))*A ∧
      b ≤ (3*(s.card:ℝ)^2/((n+1:ℝ)-B)^2)*A := by
  dsimp only
  let d := (n+1 : ℝ)-B
  have hd : 0 < d := sub_pos.mpr hgap
  let A (t : Finset ι) := subsetGamma 0 t v n
  let T (t : Finset ι) := subsetGamma B t v n
  have hsand (t : Finset ι) (ht : t ⊆ s) (hc : s.card ≤ t.card+2) :
      T t / 2 ≤ A t ∧ A t ≤ 3 * T t / 2 :=
    subsetGamma_full_sandwich hB t v (fun i hi => hv0 i (ht hi))
      (fun i hi => hvB i (ht hi)) n (hcut t ht hc)
  have hpos (t : Finset ι) (ht : t ⊆ s) (hc : s.card ≤ t.card+2) : 0 < A t := by
    have H := subsetGamma_pos hB t v (fun i hi => hvB i (ht hi)) n
    linarith [(hsand t ht hc).1]
  have hs := hsand s (Finset.Subset.rfl) (by omega)
  have hAs := hpos s (Finset.Subset.rfl) (by omega)
  have hsingle (j : ι) (hj : j ∈ s) :
      0 ≤ A (s.erase j) ∧ A (s.erase j) ≤ 3*A s/d := by
    have ht := Finset.erase_subset j s
    have hc := Finset.card_erase_add_one hj
    refine ⟨(hpos _ ht (by omega)).le, (le_div_iff₀ hd).mpr ?_⟩
    have Q := mul_le_mul_of_nonneg_right (hsand _ ht (by omega)).2 hd.le
    have H := subsetGamma_tail_erase_lower hB s hj v hvB n
    change d * T (s.erase j) ≤ T s at H
    linarith
  have hdouble (j : ι) (hj : j ∈ s) (i : ι) (hi : i ∈ s.erase j) :
      0 ≤ A ((s.erase j).erase i) ∧ A ((s.erase j).erase i) ≤ 3*A s/d^2 := by
    have ht := (Finset.erase_subset i (s.erase j)).trans (Finset.erase_subset j s)
    have hc := Finset.card_erase_add_one hj
    have hc' := Finset.card_erase_add_one hi
    refine ⟨(hpos _ ht (by omega)).le, (le_div_iff₀ (sq_pos_of_pos hd)).mpr ?_⟩
    have Q := mul_le_mul_of_nonneg_right (hsand _ ht (by omega)).2 (sq_nonneg d)
    have H := subsetGamma_tail_erase_lower hB s hj v hvB n
    have J := subsetGamma_tail_erase_lower hB (s.erase j) hi v
      (fun k hk => hvB k (Finset.mem_of_mem_erase hk)) n
    change d * T (s.erase j) ≤ T s at H
    change d * T ((s.erase j).erase i) ≤ T (s.erase j) at J
    have K := (mul_le_mul_of_nonneg_left J hd.le).trans H
    rw [← mul_assoc, ← pow_two] at K
    linarith
  let a := ∑ j ∈ s, A (s.erase j)
  let b := ∑ j ∈ s, ∑ i ∈ s.erase j, A ((s.erase j).erase i)
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun j hj => (hsingle j hj).1
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun j hj =>
    Finset.sum_nonneg fun i hi => (hdouble j hj i hi).1
  have ha : a ≤ (s.card : ℝ)*(3*A s/d) := by
    simpa using (Finset.sum_le_sum fun j hj => (hsingle j hj).2)
  have hb : b ≤ (s.card : ℝ)*((s.card : ℝ)*(3*A s/d^2)) := by
    apply (Finset.sum_le_sum (g := fun _ => (s.card : ℝ)*(3*A s/d^2)) ?_).trans
    · simp
    intro j hj
    have H := Finset.sum_le_sum fun i hi => (hdouble j hj i hi).2
    simp only [Finset.sum_const, nsmul_eq_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (show ((s.erase j).card : ℝ) ≤ s.card by
        exact_mod_cast (Finset.card_erase_le (s := s) (a := j)))
      (show 0 ≤ 3*A s/d^2 by positivity))
  refine ⟨hAs,ha0,hb0,ha.trans ?_,hb.trans ?_⟩ <;> (dsimp [A,d]; ring_nf; rfl)

/-- Explicit §8.2 bound for the gamma factor alone. The normalization by the
constant gamma integral has zero second log derivative. This does not control
the other terms in the Toda curvature. -/
theorem subsetGamma_shift_log_curvature {B : ℝ} (hB : 0 ≤ B) (s : Finset ι)
    (v : ι → ℝ) (hv0 : ∀ i ∈ s, 0 ≤ v i) (hvB : ∀ i ∈ s, v i ≤ B) (n : ℕ)
    (hgap : B < (n+1 : ℝ))
    (hcut : ∀ t ⊆ s, s.card ≤ t.card+2 →
      B ≤ ((n+t.card+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    let f := fun h => subsetGamma 0 s (fun i => v i+h) n
    0 < f 0 ∧
      |deriv (deriv (fun x => Real.log (f x))) 0| ≤
        12 * (s.card : ℝ)^2 / ((n+1 : ℝ)-B)^2 := by
  dsimp only
  let d := (n+1:ℝ)-B
  let A (t : Finset ι) := subsetGamma 0 t v n
  let a := ∑ j ∈ s, A (s.erase j)
  let b := ∑ j ∈ s, ∑ i ∈ s.erase j, A ((s.erase j).erase i)
  obtain ⟨hAs,ha0,hb0,ha,hb⟩ := subsetGamma_derivative_sums hB s v hv0 hvB n hgap hcut
  have da : a/A s ≤ 3*(s.card:ℝ)/d := (div_le_iff₀ hAs).mpr ha
  have db : b/A s ≤ 3*(s.card:ℝ)^2/d^2 := (div_le_iff₀ hAs).mpr hb
  have hd1 := subsetGamma_shift_hasDerivAt (B := 0) le_rfl s v n 0
  have hd2 := subsetGamma_shift_deriv_hasDerivAt (B := 0) le_rfl s v n 0
  simp only [add_zero] at hd1 hd2
  have E := subsetGamma_log_formula hd1 hd2 (by simpa [A] using hAs)
    (fun x => (subsetGamma_shift_hasDerivAt le_rfl s v n x).differentiableAt)
  simp only [add_zero] at E ⊢
  refine ⟨hAs, ?_⟩
  rw [E]
  change |b/A s - (-a/A s)^2| ≤ _
  rw [neg_div, neg_sq]
  have ha2 := pow_le_pow_left₀ (div_nonneg ha0 hAs.le) da 2
  have hb1 := div_nonneg hb0 hAs.le
  have N : (3*(s.card : ℝ)/d)^2 = 9*(s.card : ℝ)^2/d^2 := by ring_nf
  rw [N] at ha2
  change |b/A s - (a/A s)^2| ≤ 12*(s.card:ℝ)^2/d^2
  rw [abs_le]
  have hnon : 0 ≤ (s.card:ℝ)^2/d^2 := by positivity
  have h12 : 12*(s.card:ℝ)^2/d^2 = 12*((s.card:ℝ)^2/d^2) := mul_div_assoc _ _ _
  have h9 : 9*(s.card:ℝ)^2/d^2 = 9*((s.card:ℝ)^2/d^2) := mul_div_assoc _ _ _
  have h3 : 3*(s.card:ℝ)^2/d^2 = 3*((s.card:ℝ)^2/d^2) := mul_div_assoc _ _ _
  rw [h12]
  rw [h9] at ha2
  rw [h3] at db
  constructor <;> linarith only [ha2, hb1, db, hnon, sq_nonneg (a/A s)]

/-- The factor G in (4.1), at m=n+p+1. The factorial is Γ(m). -/
def normalizedGammaFactor {p : ℕ} (u : Fin p → ℝ) (n : ℕ) : ℝ :=
  subsetGamma 0 Finset.univ u n / ((n+p).factorial : ℝ)

theorem normalizedGammaFactor_log_curvature {p : ℕ} (u : Fin p → ℝ) (n : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hu0 : ∀ i, 0 ≤ u i) (huB : ∀ i, u i ≤ B)
    (hgap : B < (n+1 : ℝ))
    (hcut : B ≤ (((n+p+1)-2 : ℕ):ℝ)/4 * Real.exp (-2)) :
    let G := fun h => normalizedGammaFactor (fun i => u i+h) n
    0 < G 0 ∧
      |deriv (deriv (fun h => Real.log (G h))) 0| ≤ 12*(p:ℝ)^2/((n+1:ℝ)-B)^2 := by
  dsimp only
  let f := fun h => subsetGamma 0 Finset.univ (fun i => u i+h) n
  let c : ℝ := (n+p).factorial
  have hc : 0 < c := by dsimp [c]; positivity
  have h := subsetGamma_shift_log_curvature hB (Finset.univ : Finset (Fin p)) u
    (fun i _ => hu0 i) (fun i _ => huB i) n hgap (by
      intro t _ ht
      apply hcut.trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show n+p+1-2 ≤ n+t.card+1 by simp at ht; omega))
  change 0 < f 0 ∧ _ at h
  have hf := (subsetGamma_shift_hasDerivAt (B := 0) le_rfl Finset.univ u n 0).continuousAt
  have E : (fun h => Real.log (f h/c)) =ᶠ[nhds 0] fun h => Real.log (f h) - Real.log c := by
    filter_upwards [hf.eventually_ne h.1.ne'] with x hx
    exact Real.log_div hx hc.ne'
  have E' : deriv (fun h => Real.log (f h/c)) =ᶠ[nhds 0] deriv (fun h => Real.log (f h)-Real.log c) :=
    E.deriv
  change 0 < f 0/c ∧ |deriv (deriv (fun h => Real.log (f h/c))) 0| ≤ _
  refine ⟨div_pos h.1 hc, ?_⟩
  rw [E'.deriv_eq]
  rw [deriv_sub_const_fun]
  simpa using h.2

/-- Identification with the exact gamma multiplier in (4.1), without
division by the Vandermonde (so repeated nodes are included). -/
theorem correctedVandermonde_eq_normalizedGammaFactor {p : ℕ} (u : Fin p → ℝ) (n : ℕ) :
    (correctedVandermonde u n).det = (Matrix.vandermonde u).det * normalizedGammaFactor u n := by
  have E := correctedVandermonde_det_gamma_factor u n
  have F : subsetGamma 0 Finset.univ u n =
      ∫ y in Ioi (0 : ℝ), (∏ i : Fin p, (y-u i)) * (y^n * Real.exp (-y)) := by
    unfold subsetGamma polyGammaIntegral
    congr 1
    funext y
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hc : (0 : ℝ) < ((n+p).factorial : ℝ) := by positivity
  rw [normalizedGammaFactor, F, ← mul_div_assoc, ← E, mul_comm, mul_div_cancel_right₀ _ hc.ne']

/-- A uniform constant on a window containing every B=O(log q) eventually.
The remaining terms in (8.2) are not part of this estimate. -/
theorem normalizedGammaFactor_log_curvature_critical {p q : ℕ} (u : Fin p → ℝ)
    (hq : 3 ≤ q) (hp : p ≤ q+1)
    {B : ℝ} (hB : 0 ≤ B) (hu0 : ∀ i, 0 ≤ u i) (huB : ∀ i, u i ≤ B)
    (hBq : B ≤ ((q:ℝ)-1)/2)
    (hcut : B ≤ (((2*q)-2 : ℕ):ℝ)/4 * Real.exp (-2)) :
    let G := fun h => normalizedGammaFactor (fun i => u i+h) (2*q-p-1)
    0 < G 0 ∧ |deriv (deriv (fun h => Real.log (G h))) 0| ≤ 192 := by
  dsimp only
  let n := 2*q-p-1
  have hN : n+p+1 = 2*q := by dsimp [n]; omega
  have hz : (2:ℝ)*q = (n:ℝ)+p+1 := by exact_mod_cast hN.symm
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (p:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hp
  have hgap : B < (n+1:ℝ) := by linarith
  obtain ⟨hpos, H⟩ := normalizedGammaFactor_log_curvature u n hB hu0 huB hgap (by rwa [hN])
  refine ⟨hpos, H.trans ?_⟩
  let d := (n+1:ℝ)-B
  have hd : 0 < d := sub_pos.mpr hgap
  have hdiv : (p:ℝ)/d ≤ 4 := (div_le_iff₀ hd).mpr (by dsimp [d]; linarith)
  have hpow := pow_le_pow_left₀ (show 0 ≤ (p:ℝ)/d by positivity) hdiv 2
  change 12*(p:ℝ)^2/d^2 ≤ 192
  rw [mul_div_assoc, ← div_pow]
  linarith

#print axioms correctedVandermonde_eq_normalizedGammaFactor
#print axioms normalizedGammaFactor_log_curvature_critical
#print axioms normalizedGammaFactor_log_curvature
#print axioms subsetGamma_derivative_sums
#print axioms subsetGamma_shift_log_curvature
#print axioms subsetGamma_full_sandwich
#print axioms subsetGamma_tail_insert_lower
#print axioms subsetGamma_shift_deriv_hasDerivAt
end
end Nuttall.LimitTwo
