import Nuttall.DeficitILargeSliceLower
import Nuttall.DeficitILargeBudget
import Nuttall.DeficitILargeMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Nuttall.DeficitI

open Filter MeasureTheory Set
open scoped BigOperators

/-- Sharp upper and relative tail bounds for the
    actual one-coordinate slice.

    The normalization is exactly the same as in
    large_slice_central_mass_lower.
-/
theorem large_slice_tail_mass_upper
    {q n : ℕ}
    (hq : 12 ≤ q)
    (hrank : 3*(n+1) ≤ 4*q)
    (c : Fin (n+1) → ℝ)
    (j₀ : Fin (n+1))
    (hmax : ∀ j,
      |c j /
        ((2*q-(n+1)+j.val).factorial:ℝ)| ≤
      |c j₀ /
        ((2*q-(n+1)+j₀.val).factorial:ℝ)|)
    (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i)
    {X : ℝ}
    (hX : 1400*(q:ℝ) ≤ X) :
    let L := 2*q-(n+1)
    let H :=
      |c j₀ / ((L+j₀.val).factorial:ℝ)| *
        ∏ i, (1+Real.exp (4*v i))
    let hi :=
      Real.exp
        (12*(q:ℝ)*(1+17/50) -
          X*Real.exp (4*(17/50:ℝ)))
    (∫ u in Ioi (17/50:ℝ),
        shiftSliceDensity L c v X u) ≤ H*hi
    ∧
    (∫ u in Ioi (17/50:ℝ),
        shiftSliceDensity L c v X u) ≤
      (1/(8*(q:ℝ))) *
        ∫ u in Ioi (0:ℝ),
          shiftSliceDensity L c v X u := by

  classical
  dsimp only

  let L : ℕ := 2*q-(n+1)
  let m : ℕ := 2*q
  let B : ℝ := 17/50
  let F := |c j₀ / ((L+j₀.val).factorial:ℝ)|
  let V := ∏ j : Fin n, (1+Real.exp (4*v j))
  let H := F*V
  let D := shiftSliceDensity L c v X
  let hi := Real.exp
    (12*(q:ℝ)*(1+B)-X*Real.exp (4*B))
  let lo :=
    Real.exp (-18*(q:ℝ)-Real.exp (4/3)*X)/3
  let C := H*hi

  have hL : 2 ≤ L := by
    dsimp [L]
    omega

  have hLm : L+(n+1) ≤ m+1 := by
    dsimp [L,m]
    omega

  have hm₀ : (1:ℝ) ≤ (m:ℝ) := by
    exact_mod_cast
      (show 1 ≤ m by dsimp [m]; omega)

  have hmR : (m:ℝ) = 2*(q:ℝ) := by
    simp [m]

  have hqR : (12:ℝ) ≤ (q:ℝ) := by
    exact_mod_cast hq

  have hrR :
      (3:ℝ)*((n:ℝ)+1) ≤ 4*(q:ℝ) := by
    exact_mod_cast hrank

  have hpR :
      ((n+1:ℕ):ℝ) ≤ 2*(q:ℝ) := by
    push_cast
    linarith only [hrR,hqR]

  have hX₂ : 2 ≤ X := by
    linarith only [hqR,hX]

  have hX₀ : 0 ≤ X := by linarith
  have hB : 0 ≤ B := by norm_num [B]
  have hF : 0 ≤ F := abs_nonneg _

  have hH : 0 ≤ H := by
    dsimp [H,F,V]
    positivity

  have hmax' : ∀ j,
      |c j / ((L+j.val).factorial:ℝ)| ≤ F :=
    hmax

  -- Reuse integrability only.
  have hInt : IntegrableOn D (Ioi 0) :=
    (shiftSlice_tail_mass_upper
      (m := 4*q) (L := L)
      hL (by omega)
      (by dsimp [L]; omega)
      c v hF hmax' hX₂
      (B := 0) le_rfl).1

  have hslope :
      12*(q:ℝ)+1 ≤ 4*X*Real.exp (4*B) :=
    large_tail_slope_1400 hq hX

  -- Rank-dependent exponent and scalar prefactor.
  have hlin :
      (m:ℝ)+4*(n:ℝ)+7 ≤ 12*(q:ℝ) := by
    linarith only [hmR,hrR,hqR]

  have hpref :
      2*((n+1:ℕ):ℝ)*(m:ℝ) ≤
        Real.exp (12*(q:ℝ)) := by
    rw [hmR]
    have hh := mul_le_mul_of_nonneg_right hpR
      (show 0 ≤ (q:ℝ) by positivity)

    have he :=
      Real.pow_div_factorial_le_exp
        (12*(q:ℝ)) (by positivity) 2

    norm_num [Nat.factorial] at he

    nlinarith only [hh,he,sq_nonneg (q:ℝ)]

  -- Full-theta pointwise envelope.
  have henvelope (u : ℝ) (hu : 0 ≤ u) :
      D u ≤ H*Real.exp
        (12*(q:ℝ)*(1+u)-X*Real.exp (4*u)) := by

    have hV :
        (∏ j : Fin n,
          |Real.exp (4*u)-Real.exp (4*v j)|) ≤
            Real.exp (4*(n:ℝ)*u)*V := by
      calc
        _ ≤ ∏ j : Fin n,
            Real.exp (4*u)*(1+Real.exp (4*v j)) :=
          Finset.prod_le_prod₀
            (fun _ _ => abs_nonneg _)
            (fun _ _ => abs_exp_four_sub_le hu)
        _ = _ := by
          dsimp [V]
          rw [Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← Real.exp_nat_mul]
          congr 2
          ring

    have hpoly :
        ((m:ℝ)+u)*(1+u)^m ≤
          (m:ℝ)*Real.exp (((m:ℝ)+1)*u) := by
      have huE : 1+u ≤ Real.exp u := by
        linarith only [Real.add_one_le_exp u]

      have hmu :
          (m:ℝ)+u ≤ (m:ℝ)*Real.exp u := by
        have hh := mul_le_mul_of_nonneg_left huE
          (show 0 ≤ (m:ℝ) by positivity)
        nlinarith only [
          hh, mul_nonneg (sub_nonneg.2 hm₀) hu]

      calc
        _ ≤ ((m:ℝ)*Real.exp u)*(Real.exp u)^m :=
          mul_le_mul hmu
            (pow_le_pow_left₀ (by positivity) huE _)
            (by positivity) (by positivity)
        _ = _ := by
          rw [← Real.exp_nat_mul, mul_assoc,
            ← Real.exp_add]
          congr 2
          ring

    have hM :
        |∑ j : Fin (n+1),
          c j * shiftedMoment (L+j.val-1) u| ≤
        (2*Real.exp u)*((n+1:ℕ):ℝ)*F*
          (((m:ℝ)+u)*(1+u)^m) := by
      simpa only [mul_assoc] using
        abs_shiftedMoment_linearCombination_le_envelope
          (m := m) (by omega : 1 ≤ L)
          hLm c hu hmax'

    have hE :
        Real.exp
          (((m:ℝ)+4*(n:ℝ)+7)*u-X*Real.exp (4*u)) ≤
        Real.exp
          (12*(q:ℝ)*u-X*Real.exp (4*u)) :=
      Real.exp_le_exp.mpr
        (sub_le_sub_right
          (mul_le_mul_of_nonneg_right hlin hu) _)

    calc
      D u ≤
        ((2*Real.exp u)*((n+1:ℕ):ℝ)*F*
          (((m:ℝ)+u)*(1+u)^m)) *
        (Real.exp (4*(n:ℝ)*u)*V) *
        thetaOrthantWeight X u := by
          dsimp [D]
          unfold shiftSliceDensity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hM hV
              (by positivity) (by positivity))
            (Real.exp_nonneg _)

      _ ≤
        ((2*Real.exp u)*((n+1:ℕ):ℝ)*F*
          ((m:ℝ)*Real.exp (((m:ℝ)+1)*u))) *
        (Real.exp (4*(n:ℝ)*u)*V) *
        thetaOrthantWeight X u := by
          apply mul_le_mul_of_nonneg_right _
            (Real.exp_nonneg _)
          apply mul_le_mul_of_nonneg_right _
            (by dsimp [V]; positivity)
          exact mul_le_mul_of_nonneg_left hpoly
            (by positivity)

      _ =
        (2*((n+1:ℕ):ℝ)*(m:ℝ)*H) *
        (Real.exp u *
          Real.exp (((m:ℝ)+1)*u) *
          Real.exp (4*(n:ℝ)*u) *
          thetaOrthantWeight X u) := by
            dsimp [H]
            ring

      _ =
        (2*((n+1:ℕ):ℝ)*(m:ℝ)*H) *
        Real.exp
          (((m:ℝ)+4*(n:ℝ)+7)*u -
            X*Real.exp (4*u)) := by
              simp only [
                thetaOrthantWeight, ← Real.exp_add]
              congr 2 <;> ring

      _ ≤
        (Real.exp (12*(q:ℝ))*H) *
        Real.exp (12*(q:ℝ)*u-X*Real.exp (4*u)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hpref hH)
            hE (Real.exp_nonneg _)
            (mul_nonneg (Real.exp_nonneg _) hH)

      _ = _ := by
        rw [show
          12*(q:ℝ)*(1+u)-X*Real.exp (4*u) =
            12*(q:ℝ)+
              (12*(q:ℝ)*u-X*Real.exp (4*u))
                by ring,
          Real.exp_add]
        ring

  -- Preserve the complete exponential at the cutoff.
  have hpoint (u : ℝ) (hu : u ∈ Ioi B) :
      D u ≤ C*Real.exp (B-u) := by

    have ht :
        Real.exp (4*B)*(1+4*(u-B)) ≤
          Real.exp (4*u) := by
      rw [show 4*u = 4*B+4*(u-B) by ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [
          Real.add_one_le_exp (4*(u-B))])
        (Real.exp_nonneg _)

    have hXt := mul_le_mul_of_nonneg_left ht hX₀

    have hs := mul_le_mul_of_nonneg_right hslope
      (sub_nonneg.mpr hu.le)

    have he :
        12*(q:ℝ)*(1+u)-X*Real.exp (4*u) ≤
          12*(q:ℝ)*(1+B)-X*Real.exp (4*B)
            +(B-u) := by
      nlinarith only [hXt,hs]

    calc
      _ ≤ H*Real.exp
          (12*(q:ℝ)*(1+u)-X*Real.exp (4*u)) :=
        henvelope u (hB.trans hu.le)
      _ ≤ H*Real.exp
          (12*(q:ℝ)*(1+B)-X*Real.exp (4*B)
            +(B-u)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr he) hH
      _ = _ := by
        dsimp [C,hi]
        rw [Real.exp_add]
        ring

  -- Integrate the affine exponential.
  have hdom :
      (fun u : ℝ => C*Real.exp (B-u)) =
      fun u => (C*Real.exp B)*Real.exp (-u) := by
    funext u
    rw [sub_eq_add_neg, Real.exp_add]
    ring

  have hIntDom :
      IntegrableOn (fun u => C*Real.exp (B-u))
        (Ioi B) := by
    rw [hdom]
    exact (integrableOn_exp_neg_Ioi B).const_mul _

  have hupper :
      (∫ u in Ioi B, D u) ≤ H*hi := by
    change (∫ u in Ioi B, D u) ≤ C
    calc
      _ ≤ ∫ u in Ioi B, C*Real.exp (B-u) :=
        integral_mono_ae
          (hInt.mono_set (Ioi_subset_Ioi hB))
          hIntDom
          ((ae_restrict_mem measurableSet_Ioi).mono
            hpoint)
      _ = C := by
        simp_rw [hdom, integral_const_mul,
          integral_exp_neg_Ioi, mul_assoc,
          ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one]

  -- Reuse the already verified lower bound and budget.
  have hlow :
      H*lo ≤ ∫ u in Ioi (0:ℝ), D u :=
    (large_slice_central_mass_lower
      hq hrank c j₀ hmax v hv hX₂).2

  have hbudget :
      hi ≤ (1/(8*(q:ℝ)))*lo :=
    (large_tail_budget_1400 hq hrank hX).1

  refine ⟨hupper, ?_⟩

  change (∫ u in Ioi B, D u) ≤
    (1/(8*(q:ℝ))) *
      ∫ u in Ioi (0:ℝ), D u

  -- No division by H or by the slice mass.
  calc
    _ ≤ H*hi := hupper
    _ ≤ H*((1/(8*(q:ℝ)))*lo) :=
      mul_le_mul_of_nonneg_left hbudget hH
    _ = (1/(8*(q:ℝ)))*(H*lo) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hlow
        (by positivity)

#print axioms large_slice_tail_mass_upper

end Nuttall.DeficitI
