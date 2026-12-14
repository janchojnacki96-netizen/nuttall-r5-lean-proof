import Nuttall.DeficitIILiteralMixedKernel
import Nuttall.DeficitIIFirstModeVerticalSzego
import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIIFirstModeSaddlePointCorrection
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Polynomial
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.TruncatedDeformation

open scoped Matrix Matrix.Norms.Operator
open scoped BigOperators ComplexConjugate

noncomputable section

/-- CD numerator before division by h_n
    or by the separation of the two nodes. -/
def c80ClearedNumerator
    (P Q : Polynomial ℂ)
    (s : ℂ → ℂ) (w v : ℂ) : ℂ :=
  s w*s v*
    (Q.eval w*P.eval v-P.eval w*Q.eval v)

/-- Exact compatibility with the existing CD
    adapter. This is an algebraic identity,
    not a nonsingularity assertion. -/
theorem c80_cd_adapter
    (ℓ : CDFunctional) (n : ℕ)
    (a : ℂ) (s : ℂ → ℂ) (w v : ℂ) :

    cdColumnDet
      (cdGaugeY ℓ n (cdTempoLeftGauge a) s w)
      (cdGaugeY ℓ n (cdTempoLeftGauge a) s v)
    =
    c80ClearedNumerator
      (cdMonic ℓ (n+1)) (cdMonic ℓ n)
      s w v / cdNorm ℓ n := by

  calc
    _ = (Complex.exp (-a)*Complex.exp a) *
        (c80ClearedNumerator (cdMonic ℓ (n+1)) (cdMonic ℓ n) s w v / cdNorm ℓ n) := by
      simp [c80ClearedNumerator, cdGaugeY, cdColumnDet,
        cdTempoY, cdTempoLeftGauge, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, div_eq_mul_inv] <;> ring
    _ = _ := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Degree-correct polynomial data.

    Fin (r+1) is intentional: a degree-r
    monic polynomial needs r+1 coefficients.

    No orthogonality or normalization theorem
    is asserted by this structure. -/
structure C80RankRow (q r : ℕ) (e : ℝ) where
  S : TempoA16Saddle e ((r:ℝ)/(q:ℝ))
  χ : ℝ → ℝ
  c : Fin (r+1) → ℂ
  ell : ℂ
  Hinf : D8Row

def c80Exponent
    {q r : ℕ} {e : ℝ}
    (R : C80RankRow q r e) (w : ℂ) : ℂ :=
  physicalMellinOuterExponential
    R.S.a R.S.b R.S.u R.S.h R.S.R
    ((r:ℝ)/(q:ℝ)) e (q:ℝ)
    R.χ R.ell w

def c80LiteralRow
    {q r : ℕ} {e : ℝ}
    (R : C80RankRow q r e) (w : ℂ) :
    D8Row :=
  let U :=
    firstModeNormalizedRow
      q (r+1)
      R.S.a R.S.b R.S.u R.S.h R.S.R
      ((r:ℝ)/(q:ℝ))
      (4*(q:ℝ)*e) e R.χ R.c R.ell w
  WithLp.toLp 2 ![U.1,U.2]

def c80ModelRow
    {q r : ℕ} {e : ℝ}
    (R : C80RankRow q r e) (w : ℂ) :
    D8Row :=
  d8RowMul R.Hinf
    (firstModeOuterValueB16
      R.S.a R.S.b
      (4*(q:ℝ)*e) R.χ w)

/-- Exact recovery of the original polynomial.
    Only the nonzero exponential is cancelled. -/
theorem c80_recover_first
    {q r : ℕ} {e : ℝ}
    (R : C80RankRow q r e) (w : ℂ) :

    (kernelPolynomial R.c).eval w =
      c80Exponent R w*
        (c80LiteralRow R w).ofLp 0 := by

  have hE : c80Exponent R w ≠ 0 := by
    unfold c80Exponent
      physicalMellinOuterExponential
    exact Complex.exp_ne_zero _

  change (kernelPolynomial R.c).eval w =
    c80Exponent R w*
      ((kernelPolynomial R.c).eval w/
        c80Exponent R w)

  rw [mul_comm,div_mul_cancel₀ _ hE]

private theorem c80_first_le (x : D8Row) :
    ‖x.ofLp 0‖ ≤ ‖x‖ := by

  apply (sq_le_sq₀
    (norm_nonneg _) (norm_nonneg _)).mp

  rw [EuclideanSpace.norm_sq_eq]

  exact Finset.single_le_sum
    (fun j _ => sq_nonneg ‖x.ofLp j‖)
    (Finset.mem_univ (0:Fin 2))

/-- The actual outer-model budget transfers
    to its first coordinate with the D8 factor. -/
theorem c80_model_first_bound
    {q r : ℕ} {e C : ℝ}
    (R : C80RankRow q r e) (w : ℂ)

    (hN :
      ‖firstModeOuterValueB16
        R.S.a R.S.b
        (4*(q:ℝ)*e) R.χ w‖ ≤ C) :

    ‖(c80ModelRow R w).ofLp 0‖ ≤
      (Real.sqrt 2*C)*‖R.Hinf‖ := by

  exact (c80_first_le _).trans
    (d8_row_mul_norm_le_of_bound
      R.Hinf _ C hN)

/-- Exact bilinear perturbation.
    The quadratic error is retained. -/
private theorem c80_product_error
    (u v a b : ℂ)
    {δ μ X Y : ℝ}

    (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)

    (hu : ‖u-a‖ ≤ δ*X)
    (hv : ‖v-b‖ ≤ δ*Y)
    (ha : ‖a‖ ≤ μ*X)
    (hb : ‖b‖ ≤ μ*Y) :

    ‖u*v-a*b‖ ≤ (2*δ*μ+δ^2)*X*Y := by

  rw [show u*v-a*b =
    ((u-a)*b+a*(v-b))+(u-a)*(v-b)
      by ring]

  calc
    _ ≤ ‖(u-a)*b‖+‖a*(v-b)‖+
          ‖(u-a)*(v-b)‖ :=
      (norm_add_le _ _).trans
        (add_le_add (norm_add_le ((u-a)*b) (a*(v-b))) (le_refl _))

    _ ≤ (δ*X)*(μ*Y)+(μ*X)*(δ*Y)+
          (δ*X)*(δ*Y) := by

      simp only [norm_mul]

      exact add_le_add
        (add_le_add
          (mul_le_mul hu hb
            (norm_nonneg _) (by positivity))
          (mul_le_mul ha hv
            (norm_nonneg _) (by positivity)))
        (mul_le_mul hu hv
          (norm_nonneg _) (by positivity))

    _ = _ := by ring

/-- C80: the actual mixed numerator at ONE
    upper saddle and its conjugate.

    Both degree-rank rows retain their own
    exponential and infinity normalization.

    The new local receipts are explicit:
    no claim that homogeneous C78 alone
    supplies the monic rows at both nodes. -/
theorem c80_literal_mixed_numerator_budget
    (q n : ℕ) {e K M : ℝ}

    (P : C80RankRow q (n+1) e)
    (Q : C80RankRow q n e)

    (z : ℂ)
    (hq : 0 < q)
    (he : 0 < e)
    (hK : 0 ≤ K) (hM : 0 ≤ M) :

    let w := c18W P.S.a P.S.b z
    let v := conj w

    let s := tempoPhaseScalar q
      (c18LiteralG
        P.S.a P.S.b P.S.u P.S.h P.S.R
        (((n+1:ℕ):ℝ)/(q:ℝ)) e P.χ)
      P.ell

    let δ := K/((q:ℝ)*e^14)
    let μ := M/Real.sqrt e

    let A := c80Exponent Q w*c80Exponent P v
    let B := c80Exponent P w*c80Exponent Q v

    let a (t : ℂ) := (c80ModelRow P t).ofLp 0
    let b (t : ℂ) := (c80ModelRow Q t).ofLp 0

    let Num := c80ClearedNumerator
      (kernelPolynomial P.c)
      (kernelPolynomial Q.c) s w v

    let Ref := s w*s v*
      (A*b w*a v-B*a w*b v)

    -- Degree-correct C78 receipts,
    -- at both ORIGINAL mixed nodes.
    (∀ t, t=w ∨ t=v →
      ‖c80LiteralRow P t-c80ModelRow P t‖
        ≤ δ*‖P.Hinf‖ ∧
      ‖c80LiteralRow Q t-c80ModelRow Q t‖
        ≤ δ*‖Q.Hinf‖) →

    -- First-coordinate outer-model budgets.
    (∀ t, t=w ∨ t=v →
      ‖a t‖ ≤ μ*‖P.Hinf‖ ∧
      ‖b t‖ ≤ μ*‖Q.Hinf‖) →

    ‖Num-Ref‖ ≤
      ‖s w*s v‖*(‖A‖+‖B‖)*
      (2*δ*μ+δ^2)*‖P.Hinf‖*‖Q.Hinf‖ := by

  intro w v s δ μ A B a b Num Ref
    hCorr hModel

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hδ : 0 ≤ δ := by
    unfold δ
    positivity

  have hμ : 0 ≤ μ := by
    unfold μ
    positivity

  let f (t : ℂ) := (c80LiteralRow P t).ofLp 0
  let g (t : ℂ) := (c80LiteralRow Q t).ofLp 0

  have hf (t : ℂ) (ht : t=w ∨ t=v) :
      ‖f t-a t‖ ≤ δ*‖P.Hinf‖ :=

    (c80_first_le
      (c80LiteralRow P t-c80ModelRow P t)
      ).trans (hCorr t ht).1

  have hg (t : ℂ) (ht : t=w ∨ t=v) :
      ‖g t-b t‖ ≤ δ*‖Q.Hinf‖ :=

    (c80_first_le
      (c80LiteralRow Q t-c80ModelRow Q t)
      ).trans (hCorr t ht).2

  let C := (2*δ*μ+δ^2)*‖P.Hinf‖*‖Q.Hinf‖

  have h₁ :
      ‖g w*f v-b w*a v‖ ≤ C := by

    have H := c80_product_error
      (g w) (f v) (b w) (a v)
      hδ hμ (norm_nonneg _) (norm_nonneg _)
      (hg w (Or.inl rfl))
      (hf v (Or.inr rfl))
      (hModel w (Or.inl rfl)).2
      (hModel v (Or.inr rfl)).1

    exact H.trans_eq (by unfold C; ring)

  have h₂ :
      ‖f w*g v-a w*b v‖ ≤ C :=

    c80_product_error
      (f w) (g v) (a w) (b v)
      hδ hμ (norm_nonneg _) (norm_nonneg _)
      (hf w (Or.inl rfl))
      (hg v (Or.inr rfl))
      (hModel w (Or.inl rfl)).1
      (hModel v (Or.inr rfl)).2

  have hExact :
      Num-Ref =
        (s w*s v)*
          (A*(g w*f v-b w*a v)-
           B*(f w*g v-a w*b v)) := by

    unfold Num Ref c80ClearedNumerator

    rw [c80_recover_first P w,
      c80_recover_first P v,
      c80_recover_first Q w,
      c80_recover_first Q v]

    dsimp only [A,B,f,g]
    ring

  rw [hExact,norm_mul]

  calc
    _ ≤ ‖s w*s v‖*
          (‖A‖*‖g w*f v-b w*a v‖+
           ‖B‖*‖f w*g v-a w*b v‖) := by

      apply mul_le_mul_of_nonneg_left _
        (norm_nonneg _)

      exact (norm_sub_le _ _).trans_eq
        (by simp only [norm_mul])

    _ ≤ ‖s w*s v‖*(‖A‖*C+‖B‖*C) :=
      mul_le_mul_of_nonneg_left
        (add_le_add
          (mul_le_mul_of_nonneg_left
            h₁ (norm_nonneg _))
          (mul_le_mul_of_nonneg_left
            h₂ (norm_nonneg _)))
        (norm_nonneg _)

    _ = _ := by unfold C; ring

end
end Nuttall.DeficitII
