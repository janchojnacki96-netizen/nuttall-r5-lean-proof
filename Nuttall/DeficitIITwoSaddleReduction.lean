import Nuttall.DeficitIIFiniteFredholm
import Nuttall.DeficitIIRowReduction
import Nuttall.DeficitIIProductTail
import Nuttall.DeficitIILowOrderReduction
import Nuttall.DeficitIILowOrderPartition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Nuttall.DeficitII

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {α : Type*} [MeasurableSpace α]

def c9Matrix
    {j : ℕ}
    (K : α → α → ℂ)
    (x : Fin j → α) :
    Matrix (Fin j) (Fin j) ℂ :=
  Matrix.of fun i l => K (x i) (x l)

def c9Integrand
    (K : α → α → ℂ)
    (w : α → ℂ)
    (j : ℕ) (x : Fin j → α) : ℂ :=
  (c9Matrix K x).det * ∏ i, w (x i)

def c9Term
    (μ : Measure α)
    (K : α → α → ℂ)
    (w : α → ℂ)
    (j : ℕ) : ℂ :=
  (∫ x : Fin j → α,
    c9Integrand K w j x
    ∂(Measure.pi (fun _ : Fin j => μ))) /
      (j.factorial : ℂ)

/-- Local control in both arguments at one center. -/
def c9Local
    (K : α → α → ℂ)
    (S : Set α)
    (a : α)
    (η : ℝ) : Prop :=
  (∀ x ∈ S, ∀ y,
    ‖K x y - K a y‖ ≤ η) ∧
  (∀ x ∈ S, ∀ y,
    ‖K y x - K y a‖ ≤ η)

/-- Choose at most one anchor in a finite set,
and exactly one if the set is occupied. -/
private theorem c9_one_anchor
    {j : ℕ}
    (s : Finset (Fin j)) :
    ∃ t : Finset (Fin j),
      t ⊆ s ∧ t.card ≤ 1 ∧
      (s.Nonempty → t.Nonempty) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    refine ⟨{i}, ?_, by simp, ?_⟩
    · intro l hl
      rw [Finset.mem_singleton.mp hl]
      exact hi
    · intro _
      exact ⟨i, by simp⟩
  · refine ⟨∅, Finset.empty_subset _,
      by simp, ?_⟩
    intro h
    exact (hs h).elim

/-- Actual row selection for two near windows.
No measurable selection is required. -/
theorem c9_choose_rows
    {j : ℕ}
    (x : Fin j → α)
    (U V : Set α) :
    ∃ (s t : Finset (Fin j))
      (r : Fin j → Fin j),
      t.card ≤ 2 ∧
      (∀ i, i ∈ s ∨
        i ∈ c6FarIndices (U ∪ V)ᶜ x ∨
        i ∈ t) ∧
      (∀ i ∈ s, r i ∉ s) ∧
      (∀ i ∈ s,
        (x i ∈ U ∧ x (r i) ∈ U) ∨
        (x i ∈ V ∧ x (r i) ∈ V)) := by
  classical
  let u : Finset (Fin j) :=
    Finset.univ.filter (fun i => x i ∈ U)
  let v : Finset (Fin j) :=
    Finset.univ.filter (fun i => x i ∈ V)
  have hu (i : Fin j) : i ∈ u ↔ x i ∈ U := by
    simp [u]
  have hv (i : Fin j) : i ∈ v ↔ x i ∈ V := by
    simp [v]

  obtain ⟨tu, htu, htu1, htuN⟩ :=
    c9_one_anchor u
  obtain ⟨tv, htv, htv1, htvN⟩ :=
    c9_one_anchor v

  let t := tu ∪ tv
  let s := (u ∪ v) \ t

  have hreps (i : Fin j) :
      ∃ l : Fin j, i ∈ s →
        l ∈ t ∧
        ((x i ∈ U ∧ x l ∈ U) ∨
         (x i ∈ V ∧ x l ∈ V)) := by
    by_cases hi : i ∈ s
    · have hn : i ∈ u ∪ v :=
        (Finset.mem_sdiff.mp hi).1
      rcases Finset.mem_union.mp hn with hiu | hiv
      · obtain ⟨l, hl⟩ := htuN ⟨i, hiu⟩
        refine ⟨l, fun _ => ⟨?_, ?_⟩⟩
        · exact Finset.mem_union.mpr (Or.inl hl)
        · exact Or.inl
            ⟨(hu i).mp hiu, (hu l).mp (htu hl)⟩
      · obtain ⟨l, hl⟩ := htvN ⟨i, hiv⟩
        refine ⟨l, fun _ => ⟨?_, ?_⟩⟩
        · exact Finset.mem_union.mpr (Or.inr hl)
        · exact Or.inr
            ⟨(hv i).mp hiv, (hv l).mp (htv hl)⟩
    · exact ⟨i, fun hs => (hi hs).elim⟩

  let r : Fin j → Fin j :=
    fun i => Classical.choose (hreps i)

  have hr (i : Fin j) (hi : i ∈ s) :
      r i ∈ t ∧
        ((x i ∈ U ∧ x (r i) ∈ U) ∨
         (x i ∈ V ∧ x (r i) ∈ V)) :=
    Classical.choose_spec (hreps i) hi

  refine ⟨s, t, r, ?_, ?_, ?_, ?_⟩
  · change (tu ∪ tv).card ≤ 2
    exact (Finset.card_union_le tu tv).trans
      (by omega)
  · intro i
    by_cases hi : i ∈ t
    · exact Or.inr (Or.inr hi)
    by_cases hn : i ∈ u ∪ v
    · exact Or.inl
        (Finset.mem_sdiff.mpr ⟨hn, hi⟩)
    · have hnu : x i ∉ U := by
        intro h
        exact hn (Finset.mem_union.mpr
          (Or.inl ((hu i).mpr h)))
      have hnv : x i ∉ V := by
        intro h
        exact hn (Finset.mem_union.mpr
          (Or.inr ((hv i).mpr h)))
      exact Or.inr (Or.inl
        (by simp [c6FarIndices, hnu, hnv]))
  · intro i hi hir
    exact (Finset.mem_sdiff.mp hir).2 (hr i hi).1
  · intro i hi
    exact (hr i hi).2

private theorem c9_via_center
    (x y z : ℂ) (η : ℝ)
    (hx : ‖x - z‖ ≤ η)
    (hy : ‖y - z‖ ≤ η) :
    ‖x - y‖ ≤ 2 * η := by
  rw [show x - y = (x - z) - (y - z) by ring]
  calc
    _ ≤ ‖x - z‖ + ‖y - z‖ := norm_sub_le _ _
    _ ≤ η + η := add_le_add hx hy
    _ = _ := by ring

/-- Pointwise C5 bound with representatives obtained
from the actual sampling configuration. -/
theorem c9_row_receipt
    {j : ℕ}
    (K : α → α → ℂ)
    (x : Fin j → α)
    (U V : Set α)
    (a b : α)
    (C L δ : ℝ)
    (hδ : 0 ≤ δ)
    (hCL : 2 * L ≤ C)
    (hbase : ∀ x y, ‖K x y‖ ≤ C)
    (hU : c9Local K U a (L * δ))
    (hV : c9Local K V b (L * δ)) :
    ∃ s t : Finset (Fin j),
      t.card ≤ 2 ∧
      (∀ i, i ∈ s ∨
        i ∈ c6FarIndices (U ∪ V)ᶜ x ∨
        i ∈ t) ∧
      ‖(c9Matrix K x).det‖ ≤
        (j.factorial : ℝ) *
          (C ^ j * δ ^ s.card) := by
  obtain ⟨s, t, r, ht, hcover, hkeep, hside⟩ :=
    c9_choose_rows x U V
  refine ⟨s, t, ht, hcover, ?_⟩
  apply c5_norm_det_reduced_bound
    (c9Matrix K x) r s hkeep C δ
    (fun i l => hbase (x i) (x l))
  intro i hi l
  change
    ‖K (x i) (x l) -
      K (x (r i)) (x l)‖ ≤ C * δ
  have hdiff :
      ‖K (x i) (x l) -
        K (x (r i)) (x l)‖ ≤
        2 * (L * δ) := by
    rcases hside i hi with h | h
    · exact c9_via_center _ _ _ _
        (hU.1 _ h.1 _) (hU.1 _ h.2 _)
    · exact c9_via_center _ _ _ _
        (hV.1 _ h.1 _) (hV.1 _ h.2 _)
  calc
    _ ≤ 2 * (L * δ) := hdiff
    _ = (2 * L) * δ := by ring
    _ ≤ C * δ :=
      mul_le_mul_of_nonneg_right hCL hδ

/-- Actual complex Fredholm coefficient bounded by
the C6 product majorant, without a configuration split. -/
theorem c9_term_bound
    (μ : Measure α) [SigmaFinite μ]
    (K : α → α → ℂ)
    (w : α → ℂ)
    (U V : Set α)
    (a b : α)
    (C L δ W : ℝ)
    (hC : 0 ≤ C)
    (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1)
    (hCL : 2 * L ≤ C)
    (hbase : ∀ x y, ‖K x y‖ ≤ C)
    (hU : c9Local K U a (L * δ))
    (hV : c9Local K V b (L * δ))
    (hUm : MeasurableSet U)
    (hVm : MeasurableSet V)
    (hw : Integrable w μ)
    (hW : (∫ y, ‖w y‖ ∂μ) ≤ W)
    (hF : (∫ y in (U ∪ V)ᶜ,
      ‖w y‖ ∂μ) ≤ δ * W)
    (j : ℕ)
    (hI : Integrable (c9Integrand K w j)
      (Measure.pi (fun _ : Fin j => μ))) :
    ‖c9Term μ K w j‖ ≤
      (2 * C * W) ^ j * δ ^ (j - 2) := by
  let F : Set α := (U ∪ V)ᶜ
  let g := c6Density δ F (fun y => ‖w y‖)
  let G : (Fin j → α) → ℝ :=
    fun x => ‖c9Integrand K w j x‖ /
      (j.factorial : ℝ)

  obtain ⟨hg, hg₀, hmass⟩ :=
    c6_density_receipt μ δ W F
      (hUm.union hVm).compl
      (fun y => ‖w y‖) hw.norm
      (fun y => norm_nonneg _)
      hδ hW hF

  have hG : Integrable G
      (Measure.pi (fun _ : Fin j => μ)) :=
    hI.norm.div_const _

  have hpoint (x : Fin j → α) :
      G x ≤ C ^ j * δ ^ (j - 2) *
        ∏ i, g (x i) := by
    obtain ⟨s, t, ht, hcover, hD⟩ :=
      c9_row_receipt K x U V a b C L δ
        hδ.le hCL hbase hU hV
    have hc :=
      c6_row_count s (c6FarIndices F x)
        t ht hcover
    have hd :=
      c6_normalized_row_bound
        s (c6FarIndices F x)
        C δ ‖(c9Matrix K x).det‖
        hC hδ hδ₁ hc hD

    have hp : 0 ≤ ∏ i, ‖w (x i)‖ :=
      Finset.prod_nonneg
        (fun i _ => norm_nonneg _)

    calc
      G x =
          (‖(c9Matrix K x).det‖ /
            (j.factorial : ℝ)) *
            (∏ i, ‖w (x i)‖) := by
        dsimp [G, c9Integrand]
        rw [norm_mul, norm_prod]
        simp only [div_eq_mul_inv]
        ring
      _ ≤
          (C ^ j * δ ^ (j - 2) *
            (∏ i : Fin j,
              if i ∈ c6FarIndices F x
              then δ⁻¹ else 1)) *
            (∏ i, ‖w (x i)‖) :=
        mul_le_mul_of_nonneg_right hd hp
      _ = C ^ j * δ ^ (j - 2) *
          ((∏ i, ‖w (x i)‖) *
            (∏ i : Fin j,
              if i ∈ c6FarIndices F x
              then δ⁻¹ else 1)) := by ring
      _ = _ := by
        rw [c6_product_density δ F
          (fun y => ‖w y‖) x]

  have hB := c6_integral_product_bound
    μ C δ W hC hδ.le g G
    hg hg₀ hmass hG hpoint

  calc
    ‖c9Term μ K w j‖ =
        ‖∫ x : Fin j → α,
          c9Integrand K w j x
          ∂(Measure.pi (fun _ : Fin j => μ))‖ /
          (j.factorial : ℝ) := by
      simp only [c9Term, norm_div,
        Complex.norm_natCast]
    _ ≤
        (∫ x : Fin j → α,
          ‖c9Integrand K w j x‖
          ∂(Measure.pi (fun _ : Fin j => μ))) /
          (j.factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (norm_integral_le_integral_norm _)
        (Nat.cast_nonneg _)
    _ = ∫ x : Fin j → α,
          G x ∂(Measure.pi (fun _ : Fin j => μ)) := by
      unfold G
      rw [integral_div]
    _ ≤ _ := hB

/-- Order one: transport the actual coefficient
and its integrability to the parameter space. -/
theorem c9_first_term
    (μ : Measure α) [SigmaFinite μ]
    (K : α → α → ℂ)
    (w : α → ℂ)
    (hI : Integrable (c9Integrand K w 1)
      (Measure.pi (fun _ : Fin 1 => μ))) :
    Integrable (fun y => K y y * w y) μ ∧
      c9Term μ K w 1 =
        ∫ y, K y y * w y ∂μ := by
  let e : (Fin 1 → α) ≃ᵐ α :=
    MeasurableEquiv.funUnique (Fin 1) α
  have hp : MeasurePreserving e
      (Measure.pi (fun _ : Fin 1 => μ)) μ :=
    measurePreserving_funUnique μ (Fin 1)

  have he :
      (fun y => K y y * w y) ∘ e =
        c9Integrand K w 1 := by
    funext x
    change K (x 0) (x 0) * w (x 0) = _
    simp [c9Integrand, c9Matrix,
      Matrix.det_fin_one, Fin.prod_univ_one]

  constructor
  · apply (hp.integrable_comp_emb
      e.measurableEmbedding).mp
    rw [he]
    exact hI
  · have H :=
      hp.integral_comp' (fun y => K y y * w y)
    change
      (∫ x : Fin 1 → α,
        ((fun y => K y y * w y) ∘ e) x
        ∂(Measure.pi (fun _ : Fin 1 => μ))) = _
      at H
    rw [he] at H
    simpa [c9Term, Nat.factorial] using H

/-- Order two: transport to the ordinary product
used by the actual rectangular partition C8. -/
theorem c9_second_term
    (μ : Measure α) [SigmaFinite μ]
    (K : α → α → ℂ)
    (w : α → ℂ)
    (hI : Integrable (c9Integrand K w 2)
      (Measure.pi (fun _ : Fin 2 => μ))) :
    Integrable
      (c8WeightedPair
        (fun z => c7PairDet K z.1 z.2) w)
      (μ.prod μ) ∧
    c9Term μ K w 2 =
      (∫ z, c8WeightedPair
        (fun z => c7PairDet K z.1 z.2) w z
        ∂(μ.prod μ)) / 2 := by
  let D : α × α → ℂ :=
    fun z => c7PairDet K z.1 z.2
  let e : (Fin 2 → α) ≃ᵐ α × α :=
    MeasurableEquiv.finTwoArrow
  have hp : MeasurePreserving e
      (Measure.pi (fun _ : Fin 2 => μ))
      (μ.prod μ) :=
    measurePreserving_finTwoArrow μ

  have he :
      c8WeightedPair D w ∘ e =
        c9Integrand K w 2 := by
    funext x
    change
      c7PairDet K (x 0) (x 1) *
        (w (x 0) * w (x 1)) = _
    simp [c9Integrand, c9Matrix, c7PairDet,
      Matrix.det_fin_two, Fin.prod_univ_two]

  constructor
  · apply (hp.integrable_comp_emb
      e.measurableEmbedding).mp
    rw [he]
    exact hI
  · have H :=
      hp.integral_comp' (c8WeightedPair D w)
    change
      (∫ x : Fin 2 → α,
        (c8WeightedPair D w ∘ e) x
        ∂(Measure.pi (fun _ : Fin 2 => μ))) = _
      at H
    rw [he] at H
    have htwo :
        ((2 : ℕ).factorial : ℂ) = 2 := by
      norm_num [Nat.factorial]
    unfold c9Term
    rw [H, htwo]

/-- Diagonal freezing, using both arguments. -/
private theorem c9_diag_bound
    (K : α → α → ℂ)
    (S : Set α)
    (a : α)
    (L δ : ℝ)
    (h : c9Local K S a (L * δ))
    (x : α) (hx : x ∈ S) :
    ‖K x x - K a a‖ ≤ 2 * L * δ := by
  rw [show K x x - K a a =
    (K x x - K a x) +
    (K a x - K a a) by ring]
  calc
    _ ≤ ‖K x x - K a x‖ +
          ‖K a x - K a a‖ := norm_add_le _ _
    _ ≤ L * δ + L * δ :=
      add_le_add (h.1 x hx x) (h.2 x hx a)
    _ = _ := by ring

/-- Actual same-side configurations. -/
private theorem c9_pair_same_side
    (K : α → α → ℂ)
    (S : Set α)
    (a : α)
    (C L δ : ℝ)
    (hC : 0 ≤ C)
    (hbase : ∀ x y, ‖K x y‖ ≤ C)
    (h : c9Local K S a (L * δ))
    (z : α × α)
    (hz : z ∈ S ×ˢ S) :
    ‖c7PairDet K z.1 z.2‖ ≤ 4 * C * L * δ := by
  have H := c7_same_side_bound
    K ![z.1, z.2] a C L δ hC
    (fun i l => hbase _ _)
    (by
      intro i l
      fin_cases i
      · exact h.1 z.1 hz.1 _
      · exact h.1 z.2 hz.2 _)
  simpa [c7_det_eq_pair] using H

/-- Actual mixed configurations with their centers. -/
private theorem c9_pair_mixed
    (K : α → α → ℂ)
    (U V : Set α)
    (a b : α)
    (C L δ : ℝ)
    (hC : 0 ≤ C)
    (hLδ : 0 ≤ L * δ)
    (hbase : ∀ x y, ‖K x y‖ ≤ C)
    (hU : c9Local K U a (L * δ))
    (hV : c9Local K V b (L * δ))
    (z : α × α)
    (hz : z ∈ U ×ˢ V) :
    ‖c7PairDet K z.1 z.2 -
      c7PairDet K a b‖ ≤ 8 * C * L * δ := by
  have H := c7_center_bound
    K ![z.1, z.2] ![a, b]
    C L δ hC hLδ
    (fun i l => hbase _ _)
    (fun i l => hbase _ _)
    (by
      intro i l
      fin_cases i
      · exact hU.1 z.1 hz.1 _
      · exact hV.1 z.2 hz.2 _)
    (by
      intro i l
      fin_cases l
      · exact hU.2 z.1 hz.1 _
      · exact hV.2 z.2 hz.2 _)
  simpa [c7_det_eq_pair] using H

private theorem c9_pair_global
    (K : α → α → ℂ)
    (C : ℝ)
    (hC : 0 ≤ C)
    (hbase : ∀ x y, ‖K x y‖ ≤ C)
    (z : α × α) :
    ‖c7PairDet K z.1 z.2‖ ≤ 2 * C ^ 2 := by
  have H := c7_global_bound
    (c7Matrix K ![z.1, z.2]) C hC
    (fun i l => hbase _ _)
  simpa [c7_det_eq_pair] using H

/-- Scalar simplification of the exact five-region
bound delivered by C8. -/
private theorem c9_second_constants
    (C L δ P N R W : ℝ)
    (hC : 0 ≤ C)
    (hL : 0 ≤ L)
    (hδ : 0 ≤ δ)
    (hP : 0 ≤ P)
    (hN : 0 ≤ N)
    (hR : 0 ≤ R)
    (hW : P + N + R = W) :
    ((4 * C * L * δ * (P * P) +
      8 * C * L * δ * (P * N)) +
     (8 * C * L * δ * (N * P) +
      4 * C * L * δ * (N * N)) +
     2 * C ^ 2 * (W ^ 2 - (P + N) ^ 2)) / 2 ≤
      3 * C * L * δ * W ^ 2 +
      2 * C ^ 2 * W * R := by
  have hPN : P + N ≤ W := by linarith
  have hsq :
      (P + N) ^ 2 ≤ W ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hP hN) hPN 2
  have hpoly :
      2 * (P ^ 2 + N ^ 2) + 8 * P * N ≤
        3 * W ^ 2 := by
    nlinarith only [hsq, sq_nonneg (P - N)]
  have hnear :=
    mul_le_mul_of_nonneg_left hpoly
      (mul_nonneg (mul_nonneg hC hL) hδ)
  have hfar0 :
      W ^ 2 - (P + N) ^ 2 ≤ 2 * W * R := by
    rw [← hW]
    nlinarith only [sq_nonneg R]
  have hfar :=
    mul_le_mul_of_nonneg_left hfar0
      (sq_nonneg C)
  nlinarith only [hnear, hfar]

/-- Exact assembly of orders 0, 1, 2 and the
entire finite tail. -/
private theorem c9_assemble
    (p : ℕ) (hp : 2 ≤ p)
    (Q : ℂ) (T : ℕ → ℂ)
    (hQ : Q = ∑ j ∈ Finset.range (p + 1), T j)
    (h0 : T 0 = 1)
    (Z1 Z2 : ℂ)
    (E1 E2 E3 : ℝ)
    (h1 : ‖T 1 - Z1‖ ≤ E1)
    (h2 : ‖T 2 - Z2‖ ≤ E2)
    (h3 :
      ‖∑ j ∈ Finset.Ico 3 (p + 1), T j‖ ≤ E3) :
    ‖Q - (1 + Z1 + Z2)‖ ≤ E1 + E2 + E3 := by
  have hs :
      (∑ j ∈ Finset.range (p + 1), T j) =
        (∑ j ∈ Finset.range 3, T j) +
          ∑ j ∈ Finset.Ico 3 (p + 1), T j :=
    (Finset.sum_range_add_sum_Ico T
      (show 3 ≤ p + 1 by omega)).symm
  have hfirst :
      (∑ j ∈ Finset.range 3, T j) =
        T 0 + T 1 + T 2 := by
    simp [Finset.sum_range_succ]

  rw [hQ, hs, hfirst, h0]
  have he :
      (1 + T 1 + T 2 +
        (∑ j ∈ Finset.Ico 3 (p + 1), T j)) -
        (1 + Z1 + Z2) =
      ((T 1 - Z1) + (T 2 - Z2)) +
        (∑ j ∈ Finset.Ico 3 (p + 1), T j) := by
    ring
  rw [he]
  calc
    _ ≤ ‖(T 1 - Z1) + (T 2 - Z2)‖ +
          ‖∑ j ∈ Finset.Ico 3 (p + 1), T j‖ :=
      norm_add_le _ _
    _ ≤ (‖T 1 - Z1‖ + ‖T 2 - Z2‖) +
          ‖∑ j ∈ Finset.Ico 3 (p + 1), T j‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3

def c9Error (C L δ W R : ℝ) : ℝ :=
  (2 * L * δ * W + C * R) +
  (3 * C * L * δ * W ^ 2 + 2 * C ^ 2 * W * R) +
    2 * (2 * C * W) ^ 3 * δ

/-- The absolute value of any window mass is bounded
by the total absolute mass. -/
theorem c9_mass_norm_le
    (μ : Measure α)
    (w : α → ℂ)
    (hw : Integrable w μ)
    (S : Set α) :
    ‖c8Mass μ w S‖ ≤ ∫ y, ‖w y‖ ∂μ := by
  calc
    _ ≤ c8AbsMass μ w S :=
      norm_integral_le_integral_norm _
    _ ≤ _ :=
      setIntegral_le_integral hw.norm
        (Filter.Eventually.of_forall
          (fun y => norm_nonneg (w y)))

/-- Quantitative two-saddle reduction of the actual
weighted perturbation determinant.

All orders are included. The only analytic inputs
are the explicit kernel and mass bounds. -/
theorem c9_two_saddle_ratio
    {p : ℕ}
    (hp : 2 ≤ p)
    (μ : Measure α) [SigmaFinite μ]
    (A : Matrix (Fin p) (Fin p) ℂ)
    (hA : A.det ≠ 0)
    (f g : Fin p → α → ℂ)
    (w : α → ℂ)
    (hw : Integrable w μ)
    (hMom : ∀ i j,
      Integrable
        (fun y => (w y * g i y) * f j y) μ)
    (K : α → α → ℂ)
    (hK : K =
      c4Kernel f (c4Contract A⁻¹ g))
    (U V : Set α)
    (hUm : MeasurableSet U)
    (hVm : MeasurableSet V)
    (hUV : Disjoint U V)
    (a b : α)
    (C L δ : ℝ)
    (hC : 0 ≤ C)
    (hL : 0 ≤ L)
    (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1)
    (hCL : 2 * L ≤ C)
    (hbase : ∀ x y, ‖K x y‖ ≤ C)
    (hUloc : c9Local K U a (L * δ))
    (hVloc : c9Local K V b (L * δ))
    (hFar :
      c8AbsMass μ w (U ∪ V)ᶜ ≤
        δ * (∫ y, ‖w y‖ ∂μ))
    (hsmall :
      (2 * C * (∫ y, ‖w y‖ ∂μ)) * δ ≤
        1 / 2) :
    ‖(A + c3MomentMatrix μ
          (c4Weighted w g) f).det / A.det -
      (1 +
        (K a a * c8Mass μ w U +
         K b b * c8Mass μ w V) +
        c7PairDet K a b *
          (c8Mass μ w U * c8Mass μ w V))‖ ≤
      c9Error C L δ
        (∫ y, ‖w y‖ ∂μ)
        (c8AbsMass μ w (U ∪ V)ᶜ) := by

  -- Step 1: the kernel is the actual C4 kernel.

  have hMat (j : ℕ) (x : Fin j → α) :
      c9Matrix K x =
        c4KernelMatrix f
          (c4Contract A⁻¹ g) x := by
    rw [hK]
    rfl

  have hcontract :=
    c4_contract_integrable μ A⁻¹
      f (c4Weighted w g) hMom

  rw [c4_contract_weight] at hcontract

  have hWdet (j : ℕ) (x : Fin j → α) :
      (c4KernelMatrix f
        (c4Weighted w
          (c4Contract A⁻¹ g)) x).det =
        c9Integrand K w j x := by
    rw [c4_kernel_weight_det,
      c9Integrand, hMat]

  -- Integrability of every actual weighted coefficient.

  have hInt (j : ℕ) :
      Integrable (c9Integrand K w j)
        (Measure.pi (fun _ : Fin j => μ)) := by
    simpa only [hWdet] using
      c4_integrable_kernel μ f
        (c4Weighted w
          (c4Contract A⁻¹ g))
        hcontract j

  have hQ :
      (A + c3MomentMatrix μ
        (c4Weighted w g) f).det / A.det =
      ∑ j ∈ Finset.range (p + 1),
        c9Term μ K w j := by
    simpa only [c9Term, c9Integrand, hMat]
      using c4_ratio_weighted μ A hA f g w hMom

  have h0 : c9Term μ K w 0 = 1 := by
    unfold c9Term
    simpa only [c4Coeff, hWdet] using
      c4_coeff_zero μ f
        (c4Weighted w
          (c4Contract A⁻¹ g))
        hcontract

  -- Step 2: actual absolute masses and their partition.

  let W : ℝ := ∫ y, ‖w y‖ ∂μ
  let P := c8AbsMass μ w U
  let N := c8AbsMass μ w V
  let R := c8AbsMass μ w (U ∪ V)ᶜ

  have hW0 : 0 ≤ W :=
    integral_nonneg (fun y => norm_nonneg (w y))

  have hP : 0 ≤ P :=
    integral_nonneg (fun y => norm_nonneg (w y))

  have hN : 0 ≤ N :=
    integral_nonneg (fun y => norm_nonneg (w y))

  have hR0 : 0 ≤ R :=
    integral_nonneg (fun y => norm_nonneg (w y))

  have hmass : P + N + R = W := by
    change
      c8AbsMass μ w U + c8AbsMass μ w V +
        c8AbsMass μ w (U ∪ V)ᶜ = W
    rw [← c8_absMass_union μ w hw
      U V hVm hUV]
    exact integral_add_compl
      (hUm.union hVm) hw.norm

  -- Step 3: order one.

  obtain ⟨hI1, ht1⟩ :=
    c9_first_term μ K w (hInt 1)

  have e1 := c8_first_order_bound
    μ (fun y => K y y) w hw hI1
    U V hUm hVm hUV
    (K a a) (K b b)
    (2 * L * δ) C
    (fun x hx =>
      c9_diag_bound K U a L δ hUloc x hx)
    (fun x hx =>
      c9_diag_bound K V b L δ hVloc x hx)
    (fun x _ => hbase x x)

  have he1 :
      ‖c9Term μ K w 1 -
        (K a a * c8Mass μ w U +
         K b b * c8Mass μ w V)‖ ≤
        2 * L * δ * W + C * R := by
    rw [ht1]
    refine e1.trans ?_
    have hPN : P + N ≤ W := by linarith
    have hmul :=
      mul_le_mul_of_nonneg_left hPN
        (mul_nonneg
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
            hL) hδ.le)
    change
      (2 * L * δ) * P +
      (2 * L * δ) * N + C * R ≤
        2 * L * δ * W + C * R
    nlinarith only [hmul]

  -- Step 4: order two, with BOTH mixed rectangles.

  obtain ⟨hI2, ht2⟩ :=
    c9_second_term μ K w (hInt 2)

  let D : α × α → ℂ :=
    fun z => c7PairDet K z.1 z.2

  have hVU :
      ∀ z ∈ V ×ˢ U,
        ‖D z - c7PairDet K a b‖ ≤
          8 * C * L * δ := by
    intro z hz
    change
      ‖c7PairDet K z.1 z.2 -
        c7PairDet K a b‖ ≤ _
    rw [c7_pair_swap K a b]
    exact c9_pair_mixed
      K V U b a C L δ hC
      (mul_nonneg hL hδ.le)
      hbase hVloc hUloc z hz

  have e2 := c8_second_order_bound
    μ D w hw hI2
    U V hUm hVm hUV
    (c7PairDet K a b)
    (4 * C * L * δ)
    (8 * C * L * δ)
    (2 * C ^ 2)
    (fun z hz =>
      c9_pair_same_side K U a C L δ
        hC hbase hUloc z hz)
    (fun z hz =>
      c9_pair_same_side K V b C L δ
        hC hbase hVloc z hz)
    (fun z hz =>
      c9_pair_mixed K U V a b C L δ
        hC (mul_nonneg hL hδ.le)
        hbase hUloc hVloc z hz)
    hVU
    (fun z _ =>
      c9_pair_global K C hC hbase z)

  have he2 :
      ‖c9Term μ K w 2 -
        c7PairDet K a b *
          (c8Mass μ w U *
           c8Mass μ w V)‖ ≤
      3 * C * L * δ * W ^ 2 +
        2 * C ^ 2 * W * R := by
    rw [ht2]
    refine e2.trans ?_
    exact c9_second_constants
      C L δ P N R W
      hC hL hδ.le hP hN hR0 hmass

  -- Step 5: ALL orders j >= 3, uniformly in p.

  have hH : 0 ≤ 2 * C * W :=
    mul_nonneg
      (mul_nonneg
        (by norm_num : (0 : ℝ) ≤ 2) hC)
      hW0

  have htail :
      ‖∑ j ∈ Finset.Ico 3 (p + 1),
        c9Term μ K w j‖ ≤
        2 * (2 * C * W) ^ 3 * δ := by
    refine (norm_sum_le _ _).trans ?_
    exact c6_tail_bound
      p (2 * C * W) δ
      hH hδ.le hsmall
      (fun j => ‖c9Term μ K w j‖)
      (fun j _ =>
        c9_term_bound μ K w U V a b
          C L δ W hC hδ hδ₁ hCL
          hbase hUloc hVloc
          hUm hVm hw le_rfl hFar
          j (hInt j))

  -- Step 6: exact finite-series assembly.

  exact c9_assemble
    p hp _ _ hQ h0
    _ _ _ _ _
    he1 he2 htail

end

end Nuttall.DeficitII
