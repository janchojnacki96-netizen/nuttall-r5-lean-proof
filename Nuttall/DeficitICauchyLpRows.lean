import Nuttall.DeficitICauchyContourAssembly
import Mathlib.MeasureTheory.Function.L2Space

/-!
Scalar Cauchy blocks act on each Euclidean row coordinate. The lifted
operator has the same norm bound, not an additional factor of √2.
The Hilbert space is exact arclength L² including support restrictions.
-/

namespace Nuttall.DeficitI

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

noncomputable section

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι]
  {μ : Measure α} {ν : Measure β}

/-- Taking a Euclidean coordinate commutes with the a.e. representative. -/
def d8LpRowCoordinate (μ : Measure α) (j : ι) :
    Lp (EuclideanSpace ℂ ι) 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (PiLp.proj 2 (fun _ : ι => ℂ) j).compLpL 2 μ

theorem d8LpRowCoordinate_ae (f : Lp (EuclideanSpace ℂ ι) 2 μ) (j : ι) :
    d8LpRowCoordinate μ j f =ᵐ[μ] (fun t => f t j) :=
  ContinuousLinearMap.coeFn_compLpL _ _

private theorem d8L2_norm_sq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : Lp E 2 μ) :
    ‖f‖^2 = ∫ t, ‖f t‖^2 ∂μ := by
  have hpoint (t : α) : (inner ℂ (f t) (f t)).re = ‖f t‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) (f t)).symm
  calc
    ‖f‖^2 = (inner ℂ f f).re := InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) f
    _ = _ := by
      rw [MeasureTheory.L2.inner_def]
      have h := Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner (𝕜:=ℂ) f f)
      simpa only [Function.comp_def,Complex.reCLM_apply,hpoint] using h.symm

/-- Parseval for actual L² rows: the sum of scalar coordinate energies
equals the Euclidean row energy after integration. -/
theorem d8LpRow_norm_sq (f : Lp (EuclideanSpace ℂ ι) 2 μ) :
    ‖f‖^2 = ∑ j, ‖d8LpRowCoordinate μ j f‖^2 := by
  simp only [d8L2_norm_sq_integral]
  have hI : ∀ j, Integrable (fun t => ‖d8LpRowCoordinate μ j f t‖^2) μ := fun j =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
      (d8LpRowCoordinate μ j f))).mp (Lp.memLp _)
  rw [← integral_finsetSum _ (fun j _ => hI j)]
  apply integral_congr_ae
  have H := ae_all_iff.mpr (fun j => d8LpRowCoordinate_ae f j)
  filter_upwards [H] with t ht
  simp only [ht,EuclideanSpace.norm_sq_eq]

/-- Lift an arbitrary bounded scalar block to simultaneous Euclidean
rows. This applies to every diagonal or off-diagonal Cauchy block. -/
def d8ScalarBlockOnRows (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) :
    Lp (EuclideanSpace ℂ ι) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ ι) 2 ν :=
  ∑ j : ι, ((cauchyContourInsert (E := fun _ : ι => ℂ) j).compLpL 2 ν).comp
    (T.comp (d8LpRowCoordinate μ j))

theorem d8ScalarBlockOnRows_ae (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (f : Lp (EuclideanSpace ℂ ι) 2 μ) :
    d8ScalarBlockOnRows T f =ᵐ[ν]
      (fun t => WithLp.toLp 2 (fun j => (T (d8LpRowCoordinate μ j f)) t)) := by
  classical
  let F (j : ι) : Lp (EuclideanSpace ℂ ι) 2 ν :=
    ((cauchyContourInsert (E := fun _ : ι => ℂ) j).compLpL 2 ν)
      (T (d8LpRowCoordinate μ j f))
  have hF : ∀ᵐ t ∂ν, ∀ j,
      F j t = cauchyContourInsert (E := fun _ : ι => ℂ) j (T (d8LpRowCoordinate μ j f) t) :=
    ae_all_iff.mpr (fun j => ContinuousLinearMap.coeFn_compLpL _ _)
  have he : d8ScalarBlockOnRows T f = ∑ j, F j := by
    simp only [d8ScalarBlockOnRows,sum_apply,
      ContinuousLinearMap.comp_apply,F]
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ F,hF] with t ht hf
  apply PiLp.ext
  intro i
  have hsum : (∑ j, F j) t = ∑ j, F j t := by
    rw [ht,Finset.sum_apply]
  change ((∑ j, F j) t).ofLp i=(T (d8LpRowCoordinate μ i f)) t
  rw [hsum]
  change (PiLp.proj 2 (fun _ : ι => ℂ) i : EuclideanSpace ℂ ι →L[ℂ] ℂ)
    (∑ j, F j t) = _
  rw [map_sum,Fintype.sum_eq_single i]
  · rw [PiLp.proj_apply,hf i,cauchyContourInsert_apply_same]
  · intro j hji
    rw [PiLp.proj_apply,hf j,cauchyContourInsert_apply_ne hji.symm]

@[simp]
theorem d8ScalarBlockOnRows_coordinate (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (f : Lp (EuclideanSpace ℂ ι) 2 μ) (j : ι) :
    d8LpRowCoordinate ν j (d8ScalarBlockOnRows T f) =
      T (d8LpRowCoordinate μ j f) := by
  apply Lp.ext
  filter_upwards [d8LpRowCoordinate_ae (d8ScalarBlockOnRows T f) j,
    d8ScalarBlockOnRows_ae T f] with t ht hv
  rw [ht,hv]

/-- A sharp Hilbert bound, with no row-dimension loss. The separate
√2 for multiplication by the max-row-sum matrix norm is untouched. -/
theorem d8ScalarBlockOnRows_norm_le (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) :
    ‖d8ScalarBlockOnRows (ι:=ι) T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [d8LpRow_norm_sq,mul_pow,d8LpRow_norm_sq,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => by
    simp only [d8ScalarBlockOnRows_coordinate,← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (T.le_opNorm _))

/-- The input rows to the actual D8 finite assembly inherit the
checked scalar block cap verbatim. -/
theorem d8CauchyContour_rows_norm_le_scale {κ : Type*} [Fintype κ]
    (m : κ → Measure α)
    (K : CauchyContourBlocks (fun i => Lp ℂ 2 (m i)))
    {B C ρ : ℝ} (hρ : 0<ρ) (hB : 0≤B)
    (hcard : (Fintype.card κ : ℝ) ≤ C/ρ) (hK : ∀ i j, ‖K i j‖≤B) :
    ‖cauchyContourAssemble
      (E := fun i => Lp (EuclideanSpace ℂ ι) 2 (m i))
      (fun i j => d8ScalarBlockOnRows (K i j))‖ ≤ C^2*B/ρ^2 := by
  have H := cauchyContourAssemble_norm_le_scale
    (E:=fun i => Lp (EuclideanSpace ℂ ι) 2 (m i))
    (fun i j => d8ScalarBlockOnRows (K i j)) hρ hB hcard
    (fun i j => (d8ScalarBlockOnRows_norm_le (K i j)).trans (hK i j))
  simpa only [div_eq_mul_inv] using H

end

end Nuttall.DeficitI
