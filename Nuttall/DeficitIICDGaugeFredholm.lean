import Nuttall.DeficitIICDDiagonal
import Nuttall.DeficitIIFiniteFredholm
import Mathlib.Analysis.Complex.Exponential

/-! The gauge of Tempo.tex §4 in the finite Fredholm formula C4.
A real base measure is used; complex densities include any contour Jacobian. -/
namespace Nuttall.DeficitII

open MeasureTheory Matrix Filter
open scoped BigOperators Matrix Topology

noncomputable section

variable {α : Type*} [MeasurableSpace α]

def cdPowerFamily (p : ℕ) (z : α → ℂ) : Fin p → α → ℂ :=
  fun i x => (z x)^i.val

theorem cd_c4Kernel_eq (ℓ : CDFunctional) (p : ℕ)
    (z : α → ℂ) (x y : α) :
    c4Kernel (cdPowerFamily p z)
      (c4Contract (cdMoment ℓ p)⁻¹ (cdPowerFamily p z)) x y =
      cdKernel ℓ p (z x) (z y) := by
  rfl

/-- Two-sided scaling of every finite minor, including collisions. -/
theorem cd_gauge_kernelMatrix_det (ℓ : CDFunctional) (n : ℕ)
    (h0 : (cdMoment ℓ n).det ≠ 0)
    (h1 : (cdMoment ℓ (n+1)).det ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1)
    (s : ℂ → ℂ) (z : α → ℂ)
    (hs : ∀ y, DifferentiableAt ℂ s (z y))
    {k : ℕ} (x : Fin k → α) :
    (Matrix.of fun i j : Fin k =>
      cdColumnKernel (cdGaugeY ℓ n A s)
        (z (x i)) (z (x j))).det =
      (∏ i : Fin k, (s (z (x i)))^2) *
      (c4KernelMatrix (cdPowerFamily (n+1) z)
        (c4Contract (cdMoment ℓ (n+1))⁻¹
          (cdPowerFamily (n+1) z)) x).det := by

  let v := cdPowerFamily (n+1) z
  let M := c4KernelMatrix v
    (c4Contract (cdMoment ℓ (n+1))⁻¹ v) x

  let a (i : Fin k) := s (z (x i))
  let N := Matrix.of fun i j : Fin k => a j*M i j

  have he : (Matrix.of fun i j : Fin k =>
      cdColumnKernel (cdGaugeY ℓ n A s)
        (z (x i)) (z (x j))) =
      Matrix.of (fun i j : Fin k => a i*N i j) := by
    ext i j

    change cdColumnKernel (cdGaugeY ℓ n A s)
      (z (x i)) (z (x j)) = a i*(a j*M i j)

    rw [cd_gauge_kernel_eq ℓ n h0 h1 A hA s _ _
      (fun _ => hs (x i))]

    have hM : M i j =
        cdKernel ℓ (n+1) (z (x i)) (z (x j)) :=
      cd_c4Kernel_eq ℓ (n+1) z (x i) (x j)

    rw [hM]
    dsimp only [a]
    ring

  have hN : N.det = (∏ i : Fin k, a i)*M.det :=
    Matrix.det_mul_row a M

  rw [he, Matrix.det_mul_column, hN,
    ← mul_assoc, ← Finset.prod_mul_distrib] <;>
    simp only [a, M, v, pow_two]

/-- Constant left gauge exp(-c σ₃) in the physical normalization. -/
def cdTempoLeftGauge (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal
    (fun i => if i = 0 then Complex.exp (-c) else Complex.exp c)

theorem cd_tempo_leftGauge_det (c : ℂ) :
    (cdTempoLeftGauge c).det = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [cdTempoLeftGauge, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [if_true, if_pos rfl, if_neg h10, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero]

/-- The literal complex density identity for the phase in Tempo §4. -/
theorem cd_tempo_phase_weight (q G ell V f J : ℂ) :
    Complex.exp (-q*(G-ell/2))^2 *
      (f*J*Complex.exp (q*(2*G-V-ell))) =
      f*Complex.exp (-q*V)*J := by

  let a := -q*(G-ell/2)
  let b := q*(2*G-V-ell)

  have he : a+a+b = -q*V := by
    dsimp [a,b]
    ring

  change (Complex.exp a)^2*(f*J*Complex.exp b) = _

  calc
    _ = (f*J)*(Complex.exp a*Complex.exp a*Complex.exp b) := by
      ring
    _ = (f*J)*Complex.exp (a+a+b) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
    _ = _ := by
      rw [he]
      ring

/-- Literal finite Fredholm formula with the actual CD kernel and its
normalization. The analytic inputs are local agreement of U with the gauge,
differentiability of s at contour nodes and integrability of correction moments. -/
theorem cd_ratio_gauged_weighted
    (μ : Measure α) [SigmaFinite μ]
    (ℓ : CDFunctional) (n : ℕ)
    (h0 : (cdMoment ℓ n).det ≠ 0)
    (h1 : (cdMoment ℓ (n+1)).det ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1)
    (s : ℂ → ℂ) (z : α → ℂ) (ρ ν : α → ℂ)
    (U : ℂ → Fin 2 → ℂ)
    (hU : ∀ y, U =ᶠ[𝓝 (z y)] cdGaugeY ℓ n A s)
    (hs : ∀ y, DifferentiableAt ℂ s (z y))
    (hweight : ∀ y, ρ y = (s (z y))^2*ν y)
    (hint : ∀ i j : Fin (n+1), Integrable
      (fun y =>
        (ρ y*cdPowerFamily (n+1) z i y)*
          cdPowerFamily (n+1) z j y) μ) :
    ((cdMoment ℓ (n+1)) + c3MomentMatrix μ
      (c4Weighted ρ (cdPowerFamily (n+1) z))
      (cdPowerFamily (n+1) z)).det /
      (cdMoment ℓ (n+1)).det =
      ∑ k ∈ Finset.range ((n+1)+1),
        (∫ x : Fin k → α,
          (Matrix.of fun i j : Fin k =>
            cdColumnKernel U (z (x i)) (z (x j))).det *
          (∏ j : Fin k, ν (x j))
          ∂Measure.pi (fun _ : Fin k => μ)) /
          (k.factorial : ℂ) := by

  rw [c4_ratio_weighted μ (cdMoment ℓ (n+1)) h1
    (cdPowerFamily (n+1) z)
    (cdPowerFamily (n+1) z) ρ hint]

  apply Finset.sum_congr rfl
  intro k _

  apply congrArg (fun I : ℂ => I/(k.factorial : ℂ))
  apply integral_congr_ae

  exact Filter.Eventually.of_forall (fun x => by
    have hmat : (Matrix.of fun i j : Fin k =>
        cdColumnKernel U (z (x i)) (z (x j))) =
        Matrix.of (fun i j : Fin k =>
          cdColumnKernel (cdGaugeY ℓ n A s)
            (z (x i)) (z (x j))) := by
      ext i j
      exact cd_columnKernel_congr
        (hU (x i)) (hU (x j))

    dsimp only
    rw [hmat,
      cd_gauge_kernelMatrix_det ℓ n h0 h1 A hA s z hs x]

    have hp : (∏ i : Fin k, ρ (x i)) =
        (∏ i : Fin k, (s (z (x i)))^2)*
          (∏ i : Fin k, ν (x i)) := by
      simp_rw [hweight]
      rw [Finset.prod_mul_distrib]

    rw [hp]
    ring)

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.cd_gauge_kernelMatrix_det
#print axioms Nuttall.DeficitII.cd_tempo_leftGauge_det
#print axioms Nuttall.DeficitII.cd_tempo_phase_weight
#print axioms Nuttall.DeficitII.cd_ratio_gauged_weighted
