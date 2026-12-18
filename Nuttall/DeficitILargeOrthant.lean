import Nuttall.DeficitILargeSliceUpper
import Nuttall.DeficitILargeCentral
import Nuttall.ShiftSliceFactorization
import Nuttall.ShiftedOrthantSliceBound

namespace Nuttall.DeficitI

open Filter MeasureTheory Set
open scoped BigOperators

/-- Sum the relative one-coordinate tail estimates
    over the entire positive orthant. -/
theorem large_orthant_relative_tail_1400
    {q p : ℕ} {X : ℝ}
    (hq : 12 ≤ q)
    (hp : 1 ≤ p)
    (hrank : 3*p ≤ 4*q)
    (hX : 1400*(q:ℝ) ≤ X) :
    let J := shiftedOrthantIntegrand X
      (fun i _ : Fin p =>
        shiftedMoment (2*q-p+i.val-1))
    (∫ u in (thetaCentralCube p (17/50:ℝ))ᶜ,
      |J u| ∂positiveOrthant p) ≤
      (1/6:ℝ)*∫ u, |J u| ∂positiveOrthant p := by
  classical
  cases p with
  | zero => omega
  | succ n =>
    dsimp only

    let L : ℕ := 2*q-(n+1)
    let k (i : Fin (n+1)) := L+i.val-1
    let J := shiftedOrthantIntegrand X
      (fun i _ => shiftedMoment (k i))
    let η : ℝ := 1/(8*(q:ℝ))

    have hqR : (12:ℝ) ≤ (q:ℝ) := by
      exact_mod_cast hq

    have hXpos : 0 < X := by
      linarith only [hqR,hX]

    have htail :
        (∫ u in
          (thetaCentralCube (n+1) (17/50:ℝ))ᶜ,
          |J u| ∂positiveOrthant (n+1)) ≤
        ((n+1:ℕ):ℝ)*η *
          ∫ u, |J u| ∂positiveOrthant (n+1) := by

      refine integral_shiftedOrthant_compl_le_of_slices
        (B := (17/50:ℝ)) (η := η)
        (by norm_num) hXpos k ?_

      intro i

      -- All frozen coordinates are positive a.e.
      have hvPos : ∀ᵐ v ∂positiveOrthant n,
          ∀ j, v j ∈ Ioi (0:ℝ) := by
        rw [ae_all_iff]
        intro j
        exact (Measure.tendsto_eval_ae_ae
          (μ := fun _ : Fin n =>
            volume.restrict (Ioi (0:ℝ)))
          (i := j)).eventually
            (ae_restrict_mem measurableSet_Ioi)

      filter_upwards [hvPos] with v hv

      let c := shiftSliceCofactor L i v

      let b (j : Fin (n+1)) :=
        |c j / ((L+j.val).factorial:ℝ)|

      obtain ⟨j₀, _, hj₀⟩ :=
        Finset.exists_max_image
          Finset.univ b Finset.univ_nonempty

      have hmax (j : Fin (n+1)) :
          b j ≤ b j₀ :=
        hj₀ j (Finset.mem_univ j)

      -- Reuse the compiled relative slice estimate.
      have hslice :=
        (large_slice_tail_mass_upper
          hq hrank c j₀ hmax v
          (fun j => (mem_Ioi.mp (hv j)).le)
          hX).2

      let K :=
        |(Matrix.vandermonde
          (fun j => Real.exp (4*v j))).det| *
          ∏ j, thetaOrthantWeight X (v j)

      let A (x : ℝ) :=
        |J (i.insertNth
          (α := fun _ => ℝ) x v)|

      have hA :
          A = fun x =>
            K*shiftSliceDensity L c v X x :=
        funext
          (abs_shiftedOrthantIntegrand_insertNth
            L i v X)

      have hK : 0 ≤ K := by
        unfold K thetaOrthantWeight
        positivity

      change
        (∫ x in Ioi (17/50:ℝ), A x) ≤
          η * ∫ x in Ioi (0:ℝ), A x

      rw [hA, integral_const_mul,
        integral_const_mul, mul_left_comm η K]

      exact mul_le_mul_of_nonneg_left hslice hK

    -- Reuse the verified rank budget p/(8q) ≤ 1/6.
    have hrankBudget :
        ((n+1:ℕ):ℝ)*η ≤ (1/6:ℝ) :=
      (large_tail_budget_1400 hq hrank hX).2

    have hM :
        0 ≤ ∫ u, |J u| ∂positiveOrthant (n+1) :=
      integral_nonneg (fun u => abs_nonneg (J u))

    exact htail.trans
      (mul_le_mul_of_nonneg_right hrankBudget hM)

/-- The actual signed orthant integral is positive.

    This theorem does not require the extended D1
    separated-moment identity.
-/
theorem large_orthant_integral_pos_1400
    {q p : ℕ} {X : ℝ}
    (hq : 12 ≤ q)
    (hp : 1 ≤ p)
    (hrank : 3*p ≤ 4*q)
    (hX : 1400*(q:ℝ) ≤ X) :
    0 < ∫ u, shiftedOrthantIntegrand X
      (fun i _ : Fin p =>
        shiftedMoment (2*q-p+i.val-1)) u
      ∂positiveOrthant p := by

  let B : ℝ := 17/50
  let k (i : Fin p) := 2*q-p+i.val-1
  let J := shiftedOrthantIntegrand X
    (fun i _ => shiftedMoment (k i))

  have hqR : (12:ℝ) ≤ (q:ℝ) := by
    exact_mod_cast hq

  have hXpos : 0 < X := by
    linarith only [hqR,hX]

  have hI : Integrable J (positiveOrthant p) :=
    integrable_shiftedOrthant hXpos k

  have hC := measurableSet_thetaCentralCube p B

  -- Strict positivity at ordered nodes implies
  -- nonnegativity on the entire central cube.
  have hcentral :
      ∀ᵐ u ∂(positiveOrthant p).restrict
        (thetaCentralCube p B), 0 ≤ J u := by

    filter_upwards [ae_restrict_mem hC] with u hu

    exact
      (shiftedOrthantIntegrand_central_sign_of_evaluation_at_cutoff
        (r := q) (B := B)
        (large_central_eval_pos_17_50 hq hrank)
        X u
        (fun i => hu i (mem_univ i))).1

  -- Strict positivity, not merely nonnegativity.
  have hmass :
      0 < ∫ u, |J u| ∂positiveOrthant p :=
    large_actual_abs_mass_pos hq hrank hXpos

  have htail :
      (∫ u in (thetaCentralCube p B)ᶜ,
        |J u| ∂positiveOrthant p) ≤
      (1/6:ℝ)*∫ u, |J u| ∂positiveOrthant p :=
    large_orthant_relative_tail_1400
      hq hp hrank hX

  change 0 < ∫ u, J u ∂positiveOrthant p

  exact integral_pos_of_relative_tail
    hC hI hcentral hmass
    (by norm_num : (1/6:ℝ) < 1/2)
    htail

/-- Transfer the positive orthant integral to the
    physical Wronskian using the exact D1 identity.
-/
theorem large_signed_wronskian_pos_of_sep
    {q p : ℕ}
    (hq : 12 ≤ q)
    (hp : 1 ≤ p)
    (hrank : 3*p ≤ 4*q)
    {t : ℝ} (ht : 0 ≤ t)
    (hX : 1400*(q:ℝ) ≤ thetaScale t)
    (hsep :
      (2:ℝ)^p *
        ((-1:ℝ)^(p*(p-1)/2) *
          wronskian (psi (2*q)) p t) =
      (Matrix.of (fun i j : Fin p =>
        ∫ s in Ici t,
          tailMomentWeight
            (2*q-(p-1)+i.val-2) (s-t) *
          auxiliarySignedJet j.val s)).det) :
    0 < (-1:ℝ)^(p*(p-1)/2) *
      wronskian (psi (2*q)) p t := by

  have hm : p-1+2 ≤ 2*q := by omega

  rw [orthant_rep_of_separated hp hm t ht hsep]

  exact mul_pos
    (by unfold thetaScale; positivity)
    (large_orthant_integral_pos_1400
      hq hp hrank hX)

#print axioms large_orthant_relative_tail_1400
#print axioms large_orthant_integral_pos_1400
#print axioms large_signed_wronskian_pos_of_sep

end Nuttall.DeficitI
