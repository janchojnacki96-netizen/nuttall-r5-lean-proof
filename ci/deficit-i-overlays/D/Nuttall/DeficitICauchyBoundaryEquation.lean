import Nuttall.DeficitICauchyAnalyticRow
import Nuttall.DeficitICauchyLpRows
import Nuttall.DeficitID8RowNorm

/-!
Physical boundary equation from an already represented analytic row.
The signed normal uses the oriented tangent, not the outward
parameter. No pointwise normal-limit assertion about the singular
operator is needed, and no L² input is required for the physical trace
whose representative is recovered. The off-contour representation
itself remains a separate analytic obligation.
-/

namespace Nuttall.DeficitI

open Complex Set MeasureTheory Filter
open scoped ENNReal Topology Matrix

noncomputable section

/-- At τ=1 approach from the left of the oriented tangent. At τ=-1
approach from its right. This is the same sign as the oriented kernel. -/
def d8TraceApproach {ι : Type*} (A : ι → CauchyAnalyticSource)
    (ε : ι → ℝ) (τ h : ℝ) (i : ι) (s : ℝ) : ℂ :=
  (A i).point s + ((((ε i*τ)*h : ℝ) : ℂ)*I)*(A i).tangent s

abbrev d8TraceBlock {ι : Type*} (A : ι → CauchyAnalyticSource) (ε : ι → ℝ)
    (τ : ℝ) (f : CauchyFiniteArcContourL2 ι) (h : ℝ) (i j : ι) : ℝ → ℂ :=
  cauchyPiecewisePhysicalBlockRow (fun j => (A j).support) (fun j => (A j).point)
    (fun j => (A j).tangent) (fun j => (ε j : ℂ)) (d8TraceApproach A ε τ) f h i j

section Trace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- From a genuine off-contour representation and actual sectorwise
limits, identify the scalar trace. Off-diagonal convergence is local
a.e.; there is no globally bounded raw displaced touching operator. -/
theorem d8RepresentedTrace_padded
    (A : ι → CauchyAnalyticSource) (ε : ι → ℝ) (τ : ℝ)
    (T : CauchyPaddedBlocks ι) (f : CauchyFiniteArcContourL2 ι)
    (H : ℂ → ℂ) (i : ι) (Hτ : ℝ → ℂ)
    (hRep : EqOn H (fun w => ∑ j, (A j).apply (ε j : ℂ) (f.ofLp j) w)
      (⋃ j, (A j).closedSource)ᶜ)
    (hOffCurve : ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ᶠ h in 𝓝[>] (0:ℝ), d8TraceApproach A ε τ h i s ∉ ⋃ j, (A j).closedSource)
    (hD : ∃ D : ℝ → CauchyArcL2,
      Tendsto D (𝓝[>] (0:ℝ)) (𝓝 (T i i (f.ofLp i))) ∧
        ∀ᶠ h in 𝓝[>] (0:ℝ), (D h : ℝ → ℂ) =ᵐ[volume] d8TraceBlock A ε τ f h i i)
    (hOff : ∀ j, j ≠ i → ∀ᵐ s ∂volume.restrict (A i).support,
      Tendsto (fun h => d8TraceBlock A ε τ f h i j s) (𝓝[>] (0:ℝ))
        (𝓝 (T i j (f.ofLp j) s)))
    (hTrace : ∀ᵐ s ∂volume.restrict (A i).support,
      Tendsto (fun h => H (d8TraceApproach A ε τ h i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hτ s)))
    (hOut : ∀ j, ∀ᵐ s ∂(volume : Measure ℝ), s ∉ (A i).support → T i j (f.ofLp j) s = 0) :
    (A i).support.indicator Hτ =ᵐ[volume] ((cauchyContourAssemble T f).ofLp i : ℝ → ℂ) := by
  refine cauchyPiecewisePhysical_row_ae_padded (A i).support_measurable
    (V := fun h j => d8TraceBlock A ε τ f h i j)
    (P := fun h s => H (d8TraceApproach A ε τ h i s))
    ⟨hD,hOff,?_,hTrace⟩ hOut
  filter_upwards [ae_restrict_mem (A i).support_measurable,hOffCurve] with s hs hcv
  filter_upwards [hcv] with h hh
  rw [hRep hh]
  apply Finset.sum_congr rfl
  intro j _
  simp only [CauchyAnalyticSource.apply,d8TraceBlock,cauchyPiecewisePhysicalBlockRow,
    indicator_of_mem hs]

abbrev D8TraceRows (ι κ : Type*) [Fintype κ] :=
  CauchyContourL2 (fun _ : ι => Lp (EuclideanSpace ℂ κ) 2 (volume : Measure ℝ))

def d8TraceRowCoordinate (f : D8TraceRows ι κ) (k : κ) : CauchyFiniteArcContourL2 ι :=
  WithLp.toLp 2 (fun i => d8LpRowCoordinate volume k (f.ofLp i))

def d8TraceRowAssemble (T : CauchyPaddedBlocks ι) :
    CauchyContourOp (fun _ : ι => Lp (EuclideanSpace ℂ κ) 2 (volume : Measure ℝ)) :=
  cauchyContourAssemble (fun i j => d8ScalarBlockOnRows (T i j))

@[simp]
theorem d8TraceRowCoordinate_assemble (T : CauchyPaddedBlocks ι)
    (f : D8TraceRows ι κ) (k : κ) :
    d8TraceRowCoordinate (d8TraceRowAssemble T f) k =
      cauchyContourAssemble T (d8TraceRowCoordinate f k) := by
  apply PiLp.ext
  intro i
  change d8LpRowCoordinate volume k ((cauchyContourAssemble
      (fun i j => d8ScalarBlockOnRows (T i j)) f).ofLp i) =
    (cauchyContourAssemble T (d8TraceRowCoordinate f k)).ofLp i
  rw [cauchyContourAssemble_apply,cauchyContourAssemble_apply,map_sum]
  exact Finset.sum_congr rfl (fun j _ => d8ScalarBlockOnRows_coordinate _ _ _)

/-- Coordinate identities determine the physical Euclidean row a.e.
The resulting Lp member is taken from the assembled operator. -/
theorem d8TraceRow_ae_of_scalar (T : CauchyPaddedBlocks ι) (f : D8TraceRows ι κ)
    (S : ι → Set ℝ) (U : ι → ℝ → EuclideanSpace ℂ κ)
    (hScalar : ∀ i k, (S i).indicator (fun s => U i s k) =ᵐ[volume]
      ((cauchyContourAssemble T (d8TraceRowCoordinate f k)).ofLp i : ℝ → ℂ)) (i : ι) :
    (S i).indicator (U i) =ᵐ[volume] ((d8TraceRowAssemble T f).ofLp i : ℝ → EuclideanSpace ℂ κ) := by
  have H (k : κ) : (S i).indicator (fun s => U i s k) =ᵐ[volume]
      (fun s => (d8TraceRowAssemble T f).ofLp i s k) := by
    have hc := d8LpRowCoordinate_ae ((d8TraceRowAssemble T f).ofLp i) k
    change ((d8TraceRowCoordinate (d8TraceRowAssemble T f) k).ofLp i : ℝ → ℂ)
      =ᵐ[volume] _ at hc
    rw [d8TraceRowCoordinate_assemble] at hc
    exact (hScalar i k).trans hc
  filter_upwards [ae_all_iff.2 H] with s hs
  apply PiLp.ext
  intro k
  by_cases h : s ∈ S i
  · simpa only [indicator_of_mem h] using hs k
  · simpa only [indicator_of_notMem h,PiLp.zero_apply] using hs k

/-- The diagonal projector identity and common off-diagonal limits
hold on the row-valued Hilbert sum, after restricting to supported data.
For both orientations the oriented scalar jump is +identity on support. -/
theorem d8TraceRow_assemble_jump_supported (Tplus Tminus : CauchyPaddedBlocks ι)
    (P : ι → CauchyArcOp) (f : D8TraceRows ι κ)
    (hDiag : ∀ i, Tplus i i - Tminus i i=P i)
    (hOff : ∀ i j, i ≠ j → Tplus i j=Tminus i j)
    (hfix : ∀ i k, P i ((d8TraceRowCoordinate f k).ofLp i)=(d8TraceRowCoordinate f k).ofLp i) :
    d8TraceRowAssemble Tplus f - d8TraceRowAssemble Tminus f=f := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  have E (k : κ) : d8LpRowCoordinate volume k ((d8TraceRowAssemble Tplus f).ofLp i -
      (d8TraceRowAssemble Tminus f).ofLp i)=d8LpRowCoordinate volume k (f.ofLp i) := by
    rw [map_sub]
    change (d8TraceRowCoordinate (d8TraceRowAssemble Tplus f) k).ofLp i -
      (d8TraceRowCoordinate (d8TraceRowAssemble Tminus f) k).ofLp i =
        (d8TraceRowCoordinate f k).ofLp i
    rw [d8TraceRowCoordinate_assemble,d8TraceRowCoordinate_assemble]
    exact congrArg (fun U : CauchyFiniteArcContourL2 ι => U.ofLp i)
      (cauchyContourAssemble_jump_supported Tplus Tminus P hDiag hOff
        (d8TraceRowCoordinate f k) (fun j => hfix j k))
  have HE (k : κ) : (fun s => ((d8TraceRowAssemble Tplus f).ofLp i -
      (d8TraceRowAssemble Tminus f).ofLp i) s k) =ᵐ[volume] (fun s => f.ofLp i s k) := by
    have H := d8LpRowCoordinate_ae ((d8TraceRowAssemble Tplus f).ofLp i -
      (d8TraceRowAssemble Tminus f).ofLp i) k
    rw [E k] at H
    exact H.symm.trans (d8LpRowCoordinate_ae (f.ofLp i) k)
  filter_upwards [ae_all_iff.2 HE] with s hs
  apply PiLp.ext
  exact hs

private theorem d8RowMul_jump_difference (v : D8Row) (Δ : D8JumpMatrix) :
    d8RowMul v (1+Δ)-v=d8RowMul v Δ := by
  apply PiLp.ext
  intro k
  change ((v.ofLp ᵥ* (1+Δ)) k - v.ofLp k)=(v.ofLp ᵥ* Δ) k
  rw [Matrix.vecMul_add,Matrix.vecMul_one,Pi.add_apply,add_sub_cancel_left]

/-- Derive the physical homogeneous boundary equation without assuming
the incoming trace is in L². The Cauchy density must be the supported
input of the representation. Oriented Plemelj jump fixes its sign. -/
theorem d8RepresentedRow_boundary_equation
    (Tplus Tminus : CauchyPaddedBlocks ι)
    (P : ι → CauchyArcOp) (g : D8TraceRows ι (Fin 2))
    (S : ι → Set ℝ) (Hplus Hminus : ι → ℝ → D8Row) (Δ : ι → ℝ → D8JumpMatrix)
    (hPlus : ∀ i k, (S i).indicator (fun s => Hplus i s k) =ᵐ[volume]
      ((cauchyContourAssemble Tplus (d8TraceRowCoordinate g k)).ofLp i : ℝ → ℂ))
    (hMinus : ∀ i k, (S i).indicator (fun s => Hminus i s k) =ᵐ[volume]
      ((cauchyContourAssemble Tminus (d8TraceRowCoordinate g k)).ofLp i : ℝ → ℂ))
    (hJump : ∀ i, ∀ᵐ s ∂(volume : Measure ℝ), s∈S i →
      Hplus i s=d8RowMul (Hminus i s) (1+Δ i s))
    (hDiag : ∀ i, Tplus i i - Tminus i i=P i)
    (hOff : ∀ i j, i ≠ j → Tplus i j=Tminus i j)
    (hfix : ∀ i k, P i ((d8TraceRowCoordinate g k).ofLp i)=(d8TraceRowCoordinate g k).ofLp i) :
    ∃ h : D8TraceRows ι (Fin 2), h=d8TraceRowAssemble Tminus g ∧
      (∀ i, (S i).indicator (Hminus i) =ᵐ[volume] (h.ofLp i : ℝ → D8Row)) ∧
      (∀ i, (g.ofLp i : ℝ → D8Row) =ᵐ[volume] fun s => d8RowMul (h.ofLp i s) (Δ i s)) := by
  let h := d8TraceRowAssemble Tminus g
  let hp := d8TraceRowAssemble Tplus g
  have hAEp := d8TraceRow_ae_of_scalar Tplus g S Hplus hPlus
  have hAEm := d8TraceRow_ae_of_scalar Tminus g S Hminus hMinus
  have hJ : hp-h=g := d8TraceRow_assemble_jump_supported Tplus Tminus P g hDiag hOff hfix
  refine ⟨h,rfl,hAEm,?_⟩
  intro i
  have hi : hp.ofLp i-h.ofLp i=g.ofLp i :=
    congrArg (fun F : D8TraceRows ι (Fin 2) => F.ofLp i) hJ
  have hE := Lp.coeFn_sub (hp.ofLp i) (h.ofLp i)
  rw [hi] at hE
  filter_upwards [hE,hAEp i,hAEm i,hJump i] with s hG hP hM hD
  change g.ofLp i s = d8RowMul (h.ofLp i s) (Δ i s)
  change g.ofLp i s=hp.ofLp i s-h.ofLp i s at hG
  rw [hG,← hP,← hM]
  by_cases hs : s∈S i
  · rw [indicator_of_mem hs,indicator_of_mem hs,hD hs,d8RowMul_jump_difference]
  · simp [indicator_of_notMem hs,d8RowMul,Matrix.zero_vecMul]

end Trace

end

end Nuttall.DeficitI
