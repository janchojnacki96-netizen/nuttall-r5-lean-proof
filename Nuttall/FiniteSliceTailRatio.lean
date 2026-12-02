import Nuttall.FiniteSliceCutoffs
import Nuttall.ShiftSliceFiniteCentralLower
import Nuttall.ShiftSliceFiniteTailUpper
import Nuttall.ShiftSliceFactorization
import Nuttall.ShiftedOrthantSliceBound

namespace Nuttall

open Filter MeasureTheory Set
open scoped BigOperators

/-- The two analytic conditions certified by a finite slice cutoff. -/
def FiniteSliceCutoff.Valid (row : FiniteSliceCutoff) : Prop :=
  let S := row.lastRank
  let b := row.cutoff
  1 ≤ b ∧ 6*(S:ℝ)+4 < 4*Real.pi*Real.exp (4*b) ∧
    Real.log (24*(S:ℝ)^2*(2*(S:ℝ)+b))+(4*(S:ℝ)+2)*b+
      2*(S:ℝ)*Real.log b+9*(S:ℝ)-Real.pi*(Real.exp (4*b)-4) < 0

/-- The finite cutoffs give a relative bound for every individual
slice in the rank block. The bound is uniform in the other nodes. -/
theorem shiftSlice_finite_relative_tail_le_of_valid {r n : ℕ} (row : FiniteSliceCutoff)
    (hrow : row.Valid) (hr : 2 ≤ r) (hpr : n+1 ≤ r)
    (hrS : r ≤ row.lastRank) {X : ℝ} (hX : Real.pi ≤ X)
    (c : Fin (n+1) → ℝ) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    let L := 2*r-(n+1)
    (∫ u in Ioi row.cutoff, shiftSliceDensity L c v X u) ≤
      (1/(4*(row.lastRank:ℝ))) * ∫ u in Ioi (0:ℝ), shiftSliceDensity L c v X u := by
  dsimp only
  let S := row.lastRank
  let B := row.cutoff
  let L := 2*r-(n+1)
  let f (j : Fin (n+1)) := |c j / ((L+j.val).factorial:ℝ)|
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hmax (j : Fin (n+1)) : f j ≤ f j₀ := hj₀ j (Finset.mem_univ j)
  let H := f j₀ * ∏ i, (1+Real.exp (4*v i))
  have hH : 0 ≤ H := by dsimp [H,f]; positivity
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hm : 2*(n+1) ≤ 2*S := by dsimp [S]; omega
  have hLm : L+(n+1) ≤ 2*S := by dsimp [L,S]; omega
  have hS : 0 < S := by dsimp [S]; omega
  have hS' : (0:ℝ) < S := Nat.cast_pos.mpr hS
  have hpS : (n:ℝ)+1 ≤ (S:ℝ) := by exact_mod_cast hpr.trans hrS
  have hX₂ : 2 ≤ X := by linarith only [hX, Real.pi_gt_three]
  obtain ⟨hb, hslope, hcut⟩ := hrow
  change 1 ≤ B at hb
  have hb₀ : 0 ≤ B := by linarith
  have hs : 3*((2*S:ℕ):ℝ)+4 ≤ 4*X*Real.exp (4*B) := by
    calc
      _ = 6*(S:ℝ)+4 := by push_cast; ring
      _ ≤ 4*Real.pi*Real.exp (4*B) := hslope.le
      _ ≤ _ := by gcongr
  have hI := (shiftSlice_tail_mass_upper hL hm (hLm.trans (Nat.le_succ _))
    c v (abs_nonneg _) hmax hX₂ (B := 0) le_rfl).1
  have hD := shiftSlice_finite_central_mass_lower hL (Nat.le_succ _)
    (hpr.trans hrS) hLm c j₀ hmax v hv (by linarith : 0 ≤ X) hI
  have hU := shiftSlice_finite_tail_mass_upper hL hm (hLm.trans (Nat.le_succ _))
    c v (abs_nonneg _) hmax hX₂ hb hs
  let A : ℝ := (2*(S:ℝ)+B)*B^(2*S)*Real.exp ((4*(S:ℝ)+2)*B-X*Real.exp (4*B))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hP := finiteTail_prefactor_lt hS hb hX hcut
  change (∫ u in Ioi B, shiftSliceDensity L c v X u) ≤
    (1/(4*(S:ℝ))) * ∫ u in Ioi (0:ℝ), shiftSliceDensity L c v X u
  calc
    _ ≤ 2*((n:ℝ)+1)*H*A := by
      convert hU using 1
      push_cast
      dsimp only [A,H,f]
      ring_nf
    _ ≤ 2*(S:ℝ)*H*A := by gcongr
    _ = (H/(12*(S:ℝ))) *
        ((24*(S:ℝ)^2*(2*(S:ℝ)+B))*B^(2*S)*Real.exp ((4*(S:ℝ)+2)*B-X*Real.exp (4*B))) := by
      dsimp only [A]
      field_simp <;> ring
    _ ≤ (H/(12*(S:ℝ)))*Real.exp (-9*(S:ℝ)-4*X) :=
      mul_le_mul_of_nonneg_left hP.le (by positivity)
    _ = (1/(4*(S:ℝ)))*(H*Real.exp (-9*(S:ℝ)-4*X)/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

theorem shiftSlice_finite_relative_tail_le {r n : ℕ} (row : FiniteSliceCutoff)
    (hrow : checkFiniteSliceCutoff row = true) (hr : 2 ≤ r) (hpr : n+1 ≤ r)
    (hrS : r ≤ row.lastRank) {X : ℝ} (hX : Real.pi ≤ X)
    (c : Fin (n+1) → ℝ) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    let L := 2*r-(n+1)
    (∫ u in Ioi row.cutoff, shiftSliceDensity L c v X u) ≤
      (1/(4*(row.lastRank:ℝ))) * ∫ u in Ioi (0:ℝ), shiftSliceDensity L c v X u :=
  shiftSlice_finite_relative_tail_le_of_valid row (finiteSliceCutoff_sound hrow)
    hr hpr hrS hX c v hv

/-- Sum the slice estimate over p coordinates to bound the complement
of the finite block's central cube. -/
theorem shiftedOrthant_finite_relative_tail_le_of_valid {r p : ℕ} (row : FiniteSliceCutoff)
    (hrow : row.Valid) (hr : 2 ≤ r) (hp : 1 ≤ p)
    (hpr : p ≤ r) (hrS : r ≤ row.lastRank) {t : ℝ} (ht : 0 ≤ t) :
    let F := shiftedOrthantIntegrand (thetaScale t) (fun i _ : Fin p =>
      shiftedMoment (2*r-p+i.val-1))
    (∫ u in (thetaCentralCube p row.cutoff)ᶜ, |F u| ∂positiveOrthant p) ≤
      ((p:ℝ)/(4*(row.lastRank:ℝ))) * ∫ u, |F u| ∂positiveOrthant p := by
  cases p with
  | zero => omega
  | succ n =>
    let X := thetaScale t
    let L := 2*r-(n+1)
    have hX : Real.pi ≤ X := by
      unfold X thetaScale
      exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp (by linarith))
    have hb := hrow.1
    have hb' : 0 < row.cutoff := by linarith
    rw [div_eq_mul_one_div]
    apply integral_shiftedOrthant_compl_le_of_slices hb' (Real.pi_pos.trans_le hX)
    intro i
    have hvPos : ∀ᵐ v ∂positiveOrthant n, ∀ j, v j ∈ Ioi (0:ℝ) := by
      rw [ae_all_iff]
      intro j
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n => volume.restrict (Ioi (0:ℝ))) (i := j)).eventually
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hvPos] with v hv
    let A (x : ℝ) :=
      |shiftedOrthantIntegrand X (fun (j _ : Fin (n+1)) => shiftedMoment (L+j.val-1))
        (i.insertNth (α := fun _ => ℝ) x v)|
    let C := |(Matrix.vandermonde (fun j => Real.exp (4*v j))).det| *
      ∏ j, thetaOrthantWeight X (v j)
    have hA : A = fun x => C*shiftSliceDensity L (shiftSliceCofactor L i v) v X x :=
      funext (abs_shiftedOrthantIntegrand_insertNth L i v X)
    change (∫ x in Ioi row.cutoff, A x) ≤
      (1/(4*(row.lastRank:ℝ))) * ∫ x in Ioi (0:ℝ), A x
    rw [hA, integral_const_mul, integral_const_mul, mul_left_comm (1/(4*(row.lastRank:ℝ)))]
    refine mul_le_mul_of_nonneg_left (shiftSlice_finite_relative_tail_le_of_valid row hrow hr hpr hrS hX _ _ ?_) ?_
    · exact fun j => (mem_Ioi.mp (hv j)).le
    · unfold C thetaOrthantWeight
      positivity

theorem shiftedOrthant_finite_relative_tail_le {r p : ℕ} (row : FiniteSliceCutoff)
    (hrow : checkFiniteSliceCutoff row = true) (hr : 2 ≤ r) (hp : 1 ≤ p)
    (hpr : p ≤ r) (hrS : r ≤ row.lastRank) {t : ℝ} (ht : 0 ≤ t) :
    let F := shiftedOrthantIntegrand (thetaScale t) (fun i _ : Fin p =>
      shiftedMoment (2*r-p+i.val-1))
    (∫ u in (thetaCentralCube p row.cutoff)ᶜ, |F u| ∂positiveOrthant p) ≤
      ((p:ℝ)/(4*(row.lastRank:ℝ))) * ∫ u, |F u| ∂positiveOrthant p :=
  shiftedOrthant_finite_relative_tail_le_of_valid row (finiteSliceCutoff_sound hrow) hr hp hpr hrS ht

#print axioms shiftedOrthant_finite_relative_tail_le

end Nuttall
