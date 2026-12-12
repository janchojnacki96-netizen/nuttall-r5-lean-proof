import Nuttall.DeficitICauchyActualGraphStrip

/-! Exact finite cancellation at artificial horizontal seams and physical
upward graph banks. A common horizontal integrand can have different
finite subdivisions on its two sides; only its actual a.e. restrictions
are identified, not the values at a transverse graph crossing. -/

open Complex MeasureTheory Set Finset
open scoped Interval BigOperators

namespace Nuttall.DeficitI

noncomputable def graphHorizontal (f : ℂ → ℂ) (y L R : ℝ) : ℂ :=
  ∫ x in L..R, f ((x : ℂ) + (y : ℂ) * I)

noncomputable def graphUpward (f : ℂ → ℂ) (a b : ℝ) (χ dχ : ℝ → ℝ) : ℂ :=
  ∫ y in a..b, ((dχ y : ℂ) + I) * f ((χ y : ℂ) + (y : ℂ) * I)

/-- Convert a horizontal face edge to physical x. This is what allows
different artificial subdivisions on the two sides of a horizontal seam. -/
theorem graphHorizontal_affine (f : ℂ → ℂ) (y L R : ℝ) :
    (∫ t in (0:ℝ)..1, ((R-L : ℝ) : ℂ) *
      f ((L:ℂ) + (t:ℂ) * (R - L) + (y:ℂ)*I)) = graphHorizontal f y L R := by
  let g (x : ℝ) := f ((x : ℂ) + (y : ℂ)*I)
  have H := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1) g (R-L) L
  have hb : L + (R - L) * 1 = R := by ring
  rw [← intervalIntegral.integral_smul]
    at H
  simpa only [g, graphHorizontal, mul_zero, add_zero, hb, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.real_smul, mul_comm ((R:ℂ) - (L:ℂ))] using H

/-- Curved Cauchy--Goursat in physical coordinates on all four sides. -/
theorem cauchyGraphStrip_physical_boundary_eq_zero
    (f : ℂ → ℂ) (L R l r l₂ r₂ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hL : ContinuousOn L (Icc a b)) (hR : ContinuousOn R (Icc a b))
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hDL : ∀ y ∈ Ioo a b, HasDerivAt L (l y) y)
    (hDR : ∀ y ∈ Ioo a b, HasDerivAt R (r y) y)
    (hDl : ∀ y ∈ Ioo a b, HasDerivAt l (l₂ y) y)
    (hDr : ∀ y ∈ Ioo a b, HasDerivAt r (r₂ y) y)
    (hF : ContinuousOn f (Set.ofPred (fun z : ℂ => z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im))))
    (hDf : ∀ z : ℂ, z.im ∈ Ioo a b → z.re ∈ Ioo (L z.im) (R z.im) → DifferentiableAt ℂ f z)
    (hwidth : ∀ y ∈ Icc a b, L y < R y) :
    graphHorizontal f a (L a) (R a) - graphHorizontal f b (L b) (R b) +
      graphUpward f a b R r - graphUpward f a b L l = 0 := by
  have H := cauchyGraphStrip_boundary_eq_zero f L R l r l₂ r₂ a b hab
    hL hR hl hr hDL hDR hDl hDr hF hDf hwidth
  dsimp only at H
  rw [graphHorizontal_affine, graphHorizontal_affine] at H
  simpa [graphUpward, Complex.ofReal_zero, Complex.ofReal_one] using H

/-- Exact additivity for a finite sequence of interval pieces. No ordering
or positive segment length is required. The left-to-right orientation is
carried by each interval integral itself. -/
theorem graphFlux_sum_adjacent_intervals
    (f : ℝ → ℂ) (x : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, IntervalIntegrable f volume (x i) (x (i+1))) :
    (∑ i ∈ range n, ∫ t in x i..x (i+1), f t) = ∫ t in x 0..x n, f t := by
  have hi : ∀ j ≤ n, IntervalIntegrable f volume (x 0) (x j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      exact (ih (Nat.le_of_succ_le hj)).trans (h j (Nat.lt_of_succ_le hj))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih (fun i hi => h i (by omega)) (fun j hj => hi j (by omega))]
    exact intervalIntegral.integral_add_adjacent_intervals (hi n (by omega)) (h n (by omega))

/-- The ceiling of a lower slab and the floor of an upper slab may use
different subdivisions. Agreement only a.e. with a common seam trace
suffices for cancellation; values at its graph intersection points are
not constrained. -/
theorem graphFlux_artificial_slice_cancel
    (f : ℝ → ℂ) (x y : ℕ → ℝ) (n m : ℕ)
    (T B : ℕ → ℝ → ℂ) (hs : x 0 = y 0) (he : x n = y m)
    (hx : ∀ i < n, IntervalIntegrable f volume (x i) (x (i+1)))
    (hy : ∀ j < m, IntervalIntegrable f volume (y j) (y (j+1)))
    (ht : ∀ i < n, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (x i) (x (i+1)) → T i t = f t)
    (hb : ∀ j < m, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (y j) (y (j+1)) → B j t = f t) :
    (∑ j ∈ range m, ∫ t in y j..y (j+1), B j t) -
      (∑ i ∈ range n, ∫ t in x i..x (i+1), T i t) = 0 := by
  have A : (∑ i ∈ range n, ∫ t in x i..x (i+1), T i t) = ∫ t in x 0..x n, f t := by
    rw [← graphFlux_sum_adjacent_intervals f x n hx]
    exact sum_congr rfl fun i hi => intervalIntegral.integral_congr_ae (ht i (mem_range.mp hi))
  have C : (∑ j ∈ range m, ∫ t in y j..y (j+1), B j t) = ∫ t in y 0..y m, f t := by
    rw [← graphFlux_sum_adjacent_intervals f y m hy]
    exact sum_congr rfl fun j hj => intervalIntegral.integral_congr_ae (hb j (mem_range.mp hj))
  rw [A, C, hs, he, sub_self]

/-- At one internal graph oriented by increasing height, the left cell
contributes the plus bank, the right cell the minus bank. This is one
ordinary physical density integral, not two separately estimated terms. -/
theorem graphFlux_upward_bank_pair
    (fplus fminus : ℂ → ℂ) (a b : ℝ) (χ dχ : ℝ → ℝ)
    (hplus : IntervalIntegrable (fun y => ((dχ y : ℂ) + I) * fplus ((χ y : ℂ)+(y : ℂ)*I)) volume a b)
    (hminus : IntervalIntegrable (fun y => ((dχ y : ℂ) + I) * fminus ((χ y : ℂ)+(y : ℂ)*I)) volume a b) :
    graphUpward fplus a b χ dχ - graphUpward fminus a b χ dχ =
      ∫ y in a..b, ((dχ y : ℂ) + I) *
        (fplus ((χ y : ℂ)+(y : ℂ)*I) - fminus ((χ y : ℂ)+(y : ℂ)*I)) := by
  simp only [graphUpward, mul_sub]
  exact (intervalIntegral.integral_sub hplus hminus).symm

/-- Physical left is the plus side for the upward tangent dχ+i:
the signed transverse displacement strictly increases toward the left. -/
theorem graphFlux_upward_tangent_left_sign (x χ dχ : ℝ) :
    (((starRingEnd ℂ) ((dχ : ℂ) + I)) * ((x : ℂ) - (χ : ℂ))).im = χ-x := by
  simp [Complex.mul_im]

/-- Reorientation swaps the banks and flips traversal simultaneously. -/
theorem graphFlux_upward_pair_reverse (fplus fminus : ℂ → ℂ) (a b : ℝ)
    (χ dχ : ℝ → ℝ) :
    graphUpward fminus b a χ dχ - graphUpward fplus b a χ dχ =
      graphUpward fplus a b χ dχ - graphUpward fminus a b χ dχ := by
  simp only [graphUpward, intervalIntegral.integral_symm a b]
  ring

/-- If a physical bank itself is horizontal, keep its jump instead of
mistaking it for an artificial seam. Plus is above the rightward tangent. -/
theorem graphFlux_horizontal_bank_pair (fplus fminus : ℂ → ℂ) (y L R : ℝ)
    (hplus : IntervalIntegrable (fun x => fplus ((x:ℂ)+(y:ℂ)*I)) volume L R)
    (hminus : IntervalIntegrable (fun x => fminus ((x:ℂ)+(y:ℂ)*I)) volume L R) :
    graphHorizontal fplus y L R - graphHorizontal fminus y L R =
      ∫ x in L..R, fplus ((x:ℂ)+(y:ℂ)*I) - fminus ((x:ℂ)+(y:ℂ)*I) :=
  (intervalIntegral.integral_sub hplus hminus).symm

/-- Sum all cells in a horizontal slab. R i is the upward right edge of
cell i and L i its upward left edge, hence R i−L(i+1) is the interior
physical plus-minus bank sum. Works for any number of cells ≥1. -/
theorem graphFlux_slab_balance
    (Bottom Top Right Left : ℕ → ℂ) (n : ℕ)
    (h : ∀ i < n+1, Bottom i - Top i + Right i - Left i = 0) :
    ((∑ i ∈ range (n+1), Bottom i) - (∑ i ∈ range (n+1), Top i)) +
      (Right n - Left 0) + (∑ i ∈ range n, (Right i - Left (i+1))) = 0 := by
  have H : (∑ i ∈ range (n+1), (Bottom i - Top i + Right i - Left i)) = 0 := by
    exact sum_eq_zero fun i hi => h i (mem_range.mp hi)
  simp only [sum_sub_distrib, sum_add_distrib] at H ⊢
  rw [sum_range_succ Right n, sum_range_succ' Left n] at H
  linear_combination H

/-- Stack finitely many slabs after cancelling the artificial slices.
Sum only the two exterior horizontal edges and retained oriented banks.
The finitely many node arcs can be accounted for as additional retained
terms before taking their limit. -/
theorem graphFlux_stack_balance
    (B T W : ℕ → ℂ) (n : ℕ)
    (h : ∀ i < n+1, B i - T i + W i = 0)
    (hseam : ∀ i < n, B (i+1) = T i) :
    B 0 - T n + (∑ i ∈ range (n+1), W i) = 0 := by
  have H : (∑ i ∈ range (n+1), (B i - T i + W i)) = 0 := by
    exact sum_eq_zero fun i hi => h i (mem_range.mp hi)
  simp only [sum_sub_distrib, sum_add_distrib] at H
  rw [sum_range_succ' B n, sum_range_succ T n] at H
  have hue : (∑ i ∈ range n, B (i+1)) = ∑ i ∈ range n, T i :=
    sum_congr rfl fun i hi => hseam i (mem_range.mp hi)
  rw [hue] at H
  linear_combination H

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.graphHorizontal_affine
#print axioms Nuttall.DeficitI.cauchyGraphStrip_physical_boundary_eq_zero
#print axioms Nuttall.DeficitI.graphFlux_sum_adjacent_intervals
#print axioms Nuttall.DeficitI.graphFlux_artificial_slice_cancel
#print axioms Nuttall.DeficitI.graphFlux_upward_bank_pair
#print axioms Nuttall.DeficitI.graphFlux_slab_balance
#print axioms Nuttall.DeficitI.graphFlux_stack_balance
#print axioms Nuttall.DeficitI.graphFlux_upward_tangent_left_sign
#print axioms Nuttall.DeficitI.graphFlux_upward_pair_reverse
#print axioms Nuttall.DeficitI.graphFlux_horizontal_bank_pair
