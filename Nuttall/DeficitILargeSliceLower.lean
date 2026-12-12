import Nuttall.ShiftSliceFiniteCentralLower
import Nuttall.ShiftSliceTailUpper

namespace Nuttall.DeficitI

open Filter MeasureTheory Polynomial Set
open scoped BigOperators

/-- Sharp central lower bound with exactly the scale
    required by large_tail_budget_1400.

    Both the core and full absolute slice masses
    are bounded below. Zero scales are allowed.
-/
theorem large_slice_central_mass_lower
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
    {X : ℝ} (hX : 2 ≤ X) :
    let L := 2*q-(n+1)
    let H :=
      |c j₀ / ((L+j₀.val).factorial:ℝ)| *
        ∏ i, (1+Real.exp (4*v i))
    let lo :=
      Real.exp (-18*(q:ℝ)-Real.exp (4/3)*X)/3
    (H*lo ≤ ∫ u in Ioc (0:ℝ) (1/3),
      shiftSliceDensity L c v X u) ∧
    (H*lo ≤ ∫ u in Ioi (0:ℝ),
      shiftSliceDensity L c v X u) := by
  classical
  dsimp only

  let L : ℕ := 2*q-(n+1)
  let b (j : Fin (n+1)) :=
    c j / ((L+j.val).factorial:ℝ)
  let Q := shiftCentralSlicePolynomial L b
  let P := Q.map (algebraMap ℝ ℂ)
  let roots := P.roots.toList
  let s := Ioc (0:ℝ) (1/3)
  let H := |b j₀| *
    ∏ i, (1+Real.exp (4*v i))
  let w (u : ℝ) (z : ℂ) :=
    (1/2:ℝ)*min |u-z.re| (1/3)
  let model (u : ℝ) :=
    u^(L-1) *
      (∏ i : Fin roots.length, w u (roots.get i)) *
      ∏ i, min |u-v i| (1/3)

  have hL : 2 ≤ L := by
    dsimp [L]
    omega

  have hLp : L+(n+1) = 2*q := by
    dsimp [L]
    omega

  have hp : n+1 ≤ 2*q := by omega

  -- Reuse ONLY integrability, not the old upper bound.
  have hInt :
      IntegrableOn (shiftSliceDensity L c v X)
        (Ioi 0) :=
    (shiftSlice_tail_mass_upper
      (m := 4*q) (L := L)
      hL (by omega) (by omega)
      c v (abs_nonneg _) hmax hX
      (B := 0) le_rfl).1

  have hd : roots.length ≤ n+1 := by
    rw [Multiset.length_toList]
    apply (Polynomial.card_roots' P).trans
    dsimp [P,Q]
    rw [natDegree_map_eq_of_injective
      (algebraMap ℝ ℂ).injective]
    exact shiftCentralSlicePolynomial_natDegree_le _ _

  -- Existing Jensen estimate with S = 2*q.
  have hM :
      Real.exp (-9*((2*q:ℕ):ℝ))/3 ≤
        ∫ u in s, model u :=
    integral_clipped_central_model_lower
      (a := L-1) (d := roots.length)
      (n := n) (S := 2*q)
      (by omega)
      (hd.trans hp)
      (by omega)
      (fun i => (roots.get i).re) v

  have hcast :
      -9*((2*q:ℕ):ℝ) = -18*(q:ℝ) := by
    push_cast
    ring

  rw [hcast] at hM

  have hIntM : IntegrableOn model s := by
    have hc : Continuous model := by
      dsimp [model,w]
      fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self

  have hs : s ⊆ Ioi (0:ℝ) :=
    fun _ hu => hu.1

  have hpoint (u : ℝ) (hu : u ∈ s) :
      (H*Real.exp (-(Real.exp (4/3)*X))) *
        model u ≤ shiftSliceDensity L c v X u := by

    have hroot :
        (∏ i : Fin roots.length, w u (roots.get i)) =
          (P.roots.map (w u)).prod := by
      rw [← List.prod_ofFn,
        show (List.ofFn
          fun i : Fin roots.length =>
            w u (roots.get i)) =
          roots.map (w u)
          from List.ofFn_getElem_eq_map roots (w u)]
      rw [← Multiset.prod_coe, ← Multiset.map_coe]
      simp only [roots, Multiset.coe_toList]

    have hcoef :=
      abs_le_abs_shiftCentralSlicePolynomial_coeff_of_max
        hL b j₀ hmax

    have hc :
        ‖P.coeff j₀.val‖ = |Q.coeff j₀.val| := by
      simp [P,coeff_map,Complex.norm_real,Real.norm_eq_abs]

    have he : ‖P.eval (u:ℂ)‖ = |Q.eval u| := by
      rw [show (u:ℂ) = algebraMap ℝ ℂ u from rfl]
      simp only [P,eval_map,eval₂_at_apply]
      change ‖((Q.eval u : ℝ) : ℂ)‖ = |Q.eval u|
      rw [Complex.norm_real, Real.norm_eq_abs]

    have hpoly :=
      coeff_norm_mul_prod_le_eval_norm
        P j₀.val (u:ℂ) (w u)
        (fun z _ => by dsimp [w]; positivity)
        (fun z _ => by
          rw [show w u z =
              min |u-z.re| (1/3:ℝ)/2 by
                dsimp [w]
                ring]
          exact clippedDistance_mul_rootScale_le
            hu.1.le hu.2 z)

    rw [hc,he,← hroot] at hpoly

    have hP₀ :
        0 ≤ ∏ i : Fin roots.length, w u (roots.get i) := by
      dsimp [w]
      positivity

    have hQ :=
      (mul_le_mul_of_nonneg_right hcoef hP₀).trans hpoly

    have hm :
        u^(L-1) *
          (|b j₀| *
            ∏ i : Fin roots.length, w u (roots.get i)) ≤
        |∑ j : Fin (n+1),
          c j * shiftedMoment (L+j.val-1) u| := by
      rw [shiftedMoment_linearCombination_eq_polynomial
          (by omega) c hu.1 hu.2,
        abs_mul,
        abs_of_nonneg (pow_nonneg hu.1.le _)]
      exact mul_le_mul_of_nonneg_left hQ
        (pow_nonneg hu.1.le _)

    have hV :
        (∏ i, min |u-v i| (1/3)) *
          (∏ i, (1+Real.exp (4*v i))) ≤
        ∏ i, |Real.exp (4*u)-Real.exp (4*v i)| := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀
        (fun _ _ => by positivity)
        (fun i _ =>
          clippedDistance_mul_vandermondeScale_le
            hu.1.le (hv i))

    -- Essential sharper exponential constant.
    have hE :
        Real.exp (4*u) ≤ Real.exp (4/3) :=
      Real.exp_le_exp.mpr (by linarith only [hu.2])

    have hw :
        Real.exp (-(Real.exp (4/3)*X)) ≤
          thetaOrthantWeight X u := by
      unfold thetaOrthantWeight
      apply Real.exp_le_exp.mpr
      linarith only [
        hu.1,
        mul_le_mul_of_nonneg_left hE
          (show 0 ≤ X by linarith)]

    calc
      _ =
        (u^(L-1) *
          (|b j₀| *
            ∏ i : Fin roots.length, w u (roots.get i))) *
        ((∏ i, min |u-v i| (1/3)) *
          (∏ i, (1+Real.exp (4*v i)))) *
        Real.exp (-(Real.exp (4/3)*X)) := by
          dsimp [H,model]
          ring
      _ ≤ _ := by
        unfold shiftSliceDensity
        exact mul_le_mul
          (mul_le_mul hm hV
            (by positivity) (abs_nonneg _))
          hw
          (Real.exp_nonneg _)
          (by positivity)

  -- The lower bound is contributed entirely by the core.
  have hcore :
      H*(Real.exp
        (-18*(q:ℝ)-Real.exp (4/3)*X)/3) ≤
          ∫ u in s, shiftSliceDensity L c v X u := by
    calc
      _ =
        (H*Real.exp (-(Real.exp (4/3)*X))) *
          (Real.exp (-18*(q:ℝ))/3) := by
          rw [show -18*(q:ℝ)-Real.exp (4/3)*X =
            -(Real.exp (4/3)*X)+(-18*(q:ℝ))
              by ring,
            Real.exp_add]
          ring
      _ ≤
        (H*Real.exp (-(Real.exp (4/3)*X))) *
          ∫ u in s, model u :=
        mul_le_mul_of_nonneg_left hM
          (by dsimp [H]; positivity)
      _ = ∫ u in s,
          (H*Real.exp (-(Real.exp (4/3)*X))) *
            model u :=
        (integral_const_mul _ _).symm
      _ ≤ _ :=
        integral_mono_ae
          (hIntM.const_mul _)
          (hInt.mono_set hs)
          ((ae_restrict_mem measurableSet_Ioc).mono hpoint)

  refine ⟨hcore, hcore.trans ?_⟩
  exact setIntegral_mono_set hInt
    (Eventually.of_forall
      (shiftSliceDensity_nonneg L c v X))
    (Eventually.of_forall hs)

#print axioms large_slice_central_mass_lower

end Nuttall.DeficitI
