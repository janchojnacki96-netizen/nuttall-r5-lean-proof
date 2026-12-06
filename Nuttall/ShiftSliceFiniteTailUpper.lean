import Nuttall.ShiftSliceTailUpper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Nuttall

open Filter MeasureTheory Set
open scoped BigOperators

private theorem finiteSliceTail_envelope_decay {m : ℕ} {X b u : ℝ}
    (hb : 1 ≤ b) (hbu : b ≤ u) (hX : 0 ≤ X)
    (hslope : 3*(m:ℝ)+4 ≤ 4*X*Real.exp (4*b)) :
    ((m:ℝ)+u)*u^m*Real.exp ((2*(m:ℝ)+2)*u-X*Real.exp (4*u)) ≤
      ((m:ℝ)+b)*b^m*Real.exp ((2*(m:ℝ)+2)*b-X*Real.exp (4*b)) *
        Real.exp (b-u) := by
  have hb₀ : 0 ≤ b := by linarith
  have hu₀ : 0 ≤ u := hb₀.trans hbu
  let δ := u-b
  have hδ : 0 ≤ δ := sub_nonneg.mpr hbu
  have he : 1+δ ≤ Real.exp δ := by simpa only [add_comm] using Real.add_one_le_exp δ
  have hu : u ≤ b*Real.exp δ := by
    calc
      _ ≤ b*(1+δ) := by dsimp [δ] at *; nlinarith [mul_nonneg (sub_nonneg.mpr hb) hδ]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by linarith)
  have hm : (m:ℝ)+u ≤ ((m:ℝ)+b)*Real.exp δ := by
    calc
      _ ≤ ((m:ℝ)+b)*(1+δ) := by
        have hm' : (1:ℝ) ≤ (m:ℝ)+b := by linarith [Nat.cast_nonneg (α := ℝ) m]
        dsimp [δ] at *
        nlinarith [mul_nonneg (sub_nonneg.mpr hm') hδ]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hmain :
      Real.exp (4*b)*(1+4*δ) ≤ Real.exp (4*u) := by
    rw [show 4*u = 4*b+4*δ by dsimp [δ]; ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (4*δ)) (Real.exp_nonneg _)
  have hdecay :
      ((m:ℝ)+1)*δ+((2*(m:ℝ)+2)*u-X*Real.exp (4*u)) ≤
        (2*(m:ℝ)+2)*b-X*Real.exp (4*b)+(b-u) := by
    have hXexp := mul_le_mul_of_nonneg_left hmain hX
    have hδslope := mul_le_mul_of_nonneg_right hslope hδ
    dsimp [δ] at *
    nlinarith only [hXexp,hδslope]
  have hpoly : ((m:ℝ)+u)*u^m ≤ ((m:ℝ)+b)*b^m*Real.exp (((m:ℝ)+1)*δ) := by
    calc
      _ ≤ (((m:ℝ)+b)*Real.exp δ)*(b*Real.exp δ)^m :=
        mul_le_mul hm (pow_le_pow_left₀ hu₀ hu _) (pow_nonneg hu₀ _) (by positivity)
      _ = _ := by
        rw [mul_pow, ← Real.exp_nat_mul]
        rw [show ((m:ℝ)+1)*δ = δ+(m:ℝ)*δ by ring, Real.exp_add]
        ring
  calc
    _ ≤ (((m:ℝ)+b)*b^m*Real.exp (((m:ℝ)+1)*δ))*
        Real.exp ((2*(m:ℝ)+2)*u-X*Real.exp (4*u)) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = ((m:ℝ)+b)*b^m*Real.exp
        (((m:ℝ)+1)*δ+((2*(m:ℝ)+2)*u-X*Real.exp (4*u))) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      rw [mul_assoc (((m:ℝ)+b)*b^m), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdecay) (by positivity)

/-- The finite-block outer slice bound in §4.3. Above b the majorant
decays by at least exp(b-u), so integrating costs its value at b. -/
theorem shiftSlice_finite_tail_mass_upper {n L m : ℕ} (hL : 2 ≤ L)
    (hm : 2*(n+1) ≤ m) (hLm : L+(n+1) ≤ m+1)
    (c : Fin (n+1) → ℝ) (v : Fin n → ℝ) {F X b : ℝ}
    (hF : 0 ≤ F) (hmax : ∀ j, |c j / ((L+j.val).factorial:ℝ)| ≤ F)
    (hX : 2 ≤ X) (hb : 1 ≤ b) (hslope : 3*(m:ℝ)+4 ≤ 4*X*Real.exp (4*b)) :
    (∫ u in Ioi b, shiftSliceDensity L c v X u) ≤
      2*(n+1)* (F*∏ j, (1+Real.exp (4*v j))) *
        (((m:ℝ)+b)*b^m*Real.exp ((2*(m:ℝ)+2)*b-X*Real.exp (4*b))) := by
  let H := F*∏ j, (1+Real.exp (4*v j))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let C := 2*(n+1)*H * (((m:ℝ)+b)*b^m*Real.exp ((2*(m:ℝ)+2)*b-X*Real.exp (4*b)))
  have hpoint (u : ℝ) (hbu : b < u) :
      shiftSliceDensity L c v X u ≤ C*Real.exp (b-u) := by
    have hu : 1 ≤ u := hb.trans hbu.le
    have hu₀ : 0 ≤ u := by linarith
    have hV : (∏ j : Fin n, |Real.exp (4*u)-Real.exp (4*v j)|) ≤
        Real.exp (4*(n:ℝ)*u) * ∏ j, (1+Real.exp (4*v j)) := by
      calc
        _ ≤ ∏ j : Fin n, Real.exp (4*u)*(1+Real.exp (4*v j)) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_exp_four_sub_le hu₀)
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_nat_mul]
          congr 2
          ring
    have hM := abs_shiftedMoment_linearCombination_le_outer_envelope (by omega : 1 ≤ L)
      hLm c hu hmax
    have hm' : 2*((n:ℝ)+1) ≤ (m:ℝ) := by exact_mod_cast hm
    have hcoef : (1+4*(n:ℝ)+5)*u ≤ (2*(m:ℝ)+2)*u :=
      mul_le_mul_of_nonneg_right (by linarith) hu₀
    calc
      _ ≤ ((2*Real.exp u)*((n+1:ℕ):ℝ)*F*((m:ℝ)+u)*u^m) *
          (Real.exp (4*(n:ℝ)*u)*∏ j, (1+Real.exp (4*v j))) *
          thetaOrthantWeight X u := by
        unfold shiftSliceDensity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hM hV (by positivity) (by positivity))
          (by unfold thetaOrthantWeight; positivity)
      _ = 2*(n+1)*H * (((m:ℝ)+u)*u^m*
          Real.exp ((1+4*(n:ℝ)+5)*u-X*Real.exp (4*u))) := by
        unfold H thetaOrthantWeight
        push_cast
        rw [show (1+4*(n:ℝ)+5)*u-X*Real.exp (4*u) =
          u+4*(n:ℝ)*u+(5*u-X*Real.exp (4*u)) by ring, Real.exp_add, Real.exp_add]
        ring
      _ ≤ 2*(n+1)*H * (((m:ℝ)+u)*u^m*
          Real.exp ((2*(m:ℝ)+2)*u-X*Real.exp (4*u))) := by
        gcongr
      _ ≤ _ := by
        change _ ≤ (2*(n+1)*H *
          (((m:ℝ)+b)*b^m*Real.exp ((2*(m:ℝ)+2)*b-X*Real.exp (4*b))))*Real.exp (b-u)
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (finiteSliceTail_envelope_decay hb hbu.le (by linarith) hslope)
          (show 0 ≤ 2*(n+1)*H by positivity)
  have hInt := (shiftSlice_tail_mass_upper hL hm hLm c v hF hmax hX
    (B := 0) le_rfl).1.mono_set (Ioi_subset_Ioi (show 0 ≤ b by linarith))
  have hdom : (fun u : ℝ => C*Real.exp (b-u)) =
      fun u => (C*Real.exp b)*Real.exp (-u) := by
    funext u
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  have hIntDom : IntegrableOn (fun u : ℝ => C*Real.exp (b-u)) (Ioi b) := by
    rw [hdom]
    exact (integrableOn_exp_neg_Ioi b).const_mul _
  calc
    _ ≤ ∫ u in Ioi b, C*Real.exp (b-u) :=
      integral_mono_ae hInt hIntDom ((ae_restrict_mem measurableSet_Ioi).mono hpoint)
    _ = C := by
      simp_rw [hdom, integral_const_mul, integral_exp_neg_Ioi, mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, mul_one]

#print axioms shiftSlice_finite_tail_mass_upper

end Nuttall
