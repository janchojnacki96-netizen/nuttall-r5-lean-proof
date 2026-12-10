import Nuttall.DeficitICauchyArcNormalTraces
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite Hilbert direct sums of contour Cauchy blocks

Assemble separately constructed blocks on the finite PiLp 2 direct sum.
Strong convergence is required on each block, not operator-norm convergence of
the singular diagonal blocks. The actual contour decomposition, the geometric
constants and the displaced off-diagonal limits are inputs to this assembly.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Nuttall.DeficitI

section Assembly

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

/-- Finite ℓ² sum of the parameter spaces; in particular this is a Hilbert
direct sum when each summand is a complex Hilbert space. -/
abbrev CauchyContourL2 (E : ι → Type*) := PiLp 2 E

abbrev CauchyContourOp (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] :=
  CauchyContourL2 E →L[ℂ] CauchyContourL2 E

/-- Entries are indexed by target piece first and source piece second.
The types of the parameter spaces need not coincide. -/
abbrev CauchyContourBlocks (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] :=
  ∀ i j, E j →L[ℂ] E i

omit [∀ i, NormedSpace ℂ (E i)] in
theorem cauchyContourL2_norm_sq (f : CauchyContourL2 E) :
    ‖f‖ ^ 2 = ∑ i, ‖f.ofLp i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 E f

/-- The isometric insertion of one contour piece. -/
noncomputable def cauchyContourInsert (i : ι) : E i →L[ℂ] CauchyContourL2 E := by
  classical
  let L : E i →ₗ[ℂ] CauchyContourL2 E :=
    (WithLp.linearEquiv 2 ℂ (∀ j, E j)).symm.toLinearMap.comp (LinearMap.single ℂ E i)
  exact L.mkContinuous 1 fun x => by
    change ‖PiLp.single 2 i x‖ ≤ 1 * ‖x‖
    rw [PiLp.norm_single, one_mul]

theorem cauchyContourInsert_norm (i : ι) (x : E i) :
    ‖cauchyContourInsert i x‖ = ‖x‖ := by
  classical
  exact PiLp.norm_single 2 E i x

@[simp] theorem cauchyContourInsert_apply_same (i : ι) (x : E i) :
    (cauchyContourInsert i x).ofLp i = x := by
  classical
  exact PiLp.single_eq_same 2 i x

@[simp] theorem cauchyContourInsert_apply_ne {i j : ι} (h : j ≠ i) (x : E i) :
    (cauchyContourInsert i x).ofLp j = 0 := by
  classical
  exact PiLp.single_eq_of_ne 2 h x

/-- The continuous matrix operator on the Hilbert direct sum. -/
noncomputable def cauchyContourAssemble (K : CauchyContourBlocks E) : CauchyContourOp E :=
  ∑ i, ∑ j, (cauchyContourInsert i).comp ((K i j).comp (PiLp.proj 2 E j))

@[simp] theorem cauchyContourAssemble_apply (K : CauchyContourBlocks E)
    (f : CauchyContourL2 E) (i : ι) :
    (cauchyContourAssemble K f).ofLp i = ∑ j, K i j (f.ofLp j) := by
  classical
  change (PiLp.proj 2 E i : CauchyContourL2 E →L[ℂ] E i)
      (cauchyContourAssemble K f) = _
  simp only [cauchyContourAssemble, sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    exact Finset.sum_eq_zero fun k _ => cauchyContourInsert_apply_ne hj.symm _

/-- Summing the operator norms of the entries is valid in the ℓ² norm:
each coordinate insertion is isometric and each projection contractive. -/
theorem cauchyContourAssemble_norm_le_sum (K : CauchyContourBlocks E) :
    ‖cauchyContourAssemble K‖ ≤ ∑ i, ∑ j, ‖K i j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => norm_nonneg _) fun f => ?_
  simp only [cauchyContourAssemble, sum_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  calc
    ‖∑ i, ∑ j, cauchyContourInsert i (K i j (f.ofLp j))‖
        ≤ ∑ i, ‖∑ j, cauchyContourInsert i (K i j (f.ofLp j))‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖K i j‖ * ‖f‖ := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [cauchyContourInsert_norm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f j) (norm_nonneg _))
    _ = (∑ i, ∑ j, ‖K i j‖) * ‖f‖ := by simp only [Finset.sum_mul]

theorem cauchyContourAssemble_norm_le_card_sq (K : CauchyContourBlocks E)
    {B : ℝ} (hB : ∀ i j, ‖K i j‖ ≤ B) :
    ‖cauchyContourAssemble K‖ ≤ (Fintype.card ι : ℝ) ^ 2 * B := by
  apply (cauchyContourAssemble_norm_le_sum K).trans
  calc
    ∑ i, ∑ j, ‖K i j‖ ≤ ∑ _i : ι, ∑ _j : ι, B :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hB i j
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

/-- If the actual contour has at most C/ρ pieces and each matrix block
has norm at most B, its boundary operator is bounded by C² B ρ⁻². -/
theorem cauchyContourAssemble_norm_le_scale (K : CauchyContourBlocks E)
    {B C ρ : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hcard : (Fintype.card ι : ℝ) ≤ C / ρ) (hK : ∀ i j, ‖K i j‖ ≤ B) :
    ‖cauchyContourAssemble K‖ ≤ C ^ 2 * B * (ρ ^ 2)⁻¹ := by
  have hC : 0 ≤ C := (mul_nonneg (Nat.cast_nonneg _) hρ.le).trans ((le_div_iff₀ hρ).mp hcard)
  have hc : 0 ≤ C / ρ := div_nonneg hC hρ.le
  calc
    ‖cauchyContourAssemble K‖ ≤ (Fintype.card ι : ℝ) ^ 2 * B :=
      cauchyContourAssemble_norm_le_card_sq K hK
    _ ≤ (C / ρ) ^ 2 * B := mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (Nat.cast_nonneg _) hc).2 hcard) hB
    _ = _ := by rw [div_pow, div_eq_mul_inv]; ring

/-- Strong convergence of a finite matrix follows from strong convergence
on every block, with no change of the Hilbert norm. -/
theorem cauchyContourAssemble_strongLimit {α : Type*} {l : Filter α}
    (K : α → CauchyContourBlocks E) (T : CauchyContourBlocks E)
    (hK : ∀ i j x, Tendsto (fun h => K h i j x) l (𝓝 (T i j x)))
    (f : CauchyContourL2 E) :
    Tendsto (fun h => cauchyContourAssemble (K h) f) l (𝓝 (cauchyContourAssemble T f)) := by
  let G (h : α) (i : ι) : E i := ∑ j, K h i j (f.ofLp j)
  let a (i : ι) : E i := ∑ j, T i j (f.ofLp j)
  have hg : Tendsto G l (𝓝 a) := tendsto_pi_nhds.2 fun i =>
    tendsto_finsetSum Finset.univ fun j _ => hK i j (f.ofLp j)
  have hg' := ((PiLp.continuous_toLp 2 E).tendsto a).comp hg
  have hK' (h : α) : WithLp.toLp 2 (G h) = cauchyContourAssemble (K h) f :=
    PiLp.ext fun i => (cauchyContourAssemble_apply (K h) f i).symm
  have hT' : WithLp.toLp 2 a = cauchyContourAssemble T f :=
    PiLp.ext fun i => (cauchyContourAssemble_apply T f i).symm
  simpa only [Function.comp_def, hK', hT'] using hg'

/-- The direct sum of piecewise jump operators, usually the support
projections in the zero-extended realization. -/
noncomputable def cauchyContourDiag (J : ∀ i, E i →L[ℂ] E i) : CauchyContourOp E :=
  ∑ i, (cauchyContourInsert i).comp ((J i).comp (PiLp.proj 2 E i))

@[simp] theorem cauchyContourDiag_apply (J : ∀ i, E i →L[ℂ] E i)
    (f : CauchyContourL2 E) (i : ι) :
    (cauchyContourDiag J f).ofLp i = J i (f.ofLp i) := by
  classical
  change (PiLp.proj 2 E i : CauchyContourL2 E →L[ℂ] E i) (cauchyContourDiag J f) = _
  simp only [cauchyContourDiag, sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    exact cauchyContourInsert_apply_ne hj.symm _

/-- A common incoming and outgoing limit on off-diagonal blocks contributes
no jump. The diagonal terms are not replaced by the full-space identity. -/
theorem cauchyContourAssemble_jump (Tplus Tminus : CauchyContourBlocks E)
    (J : ∀ i, E i →L[ℂ] E i)
    (hdiag : ∀ i, Tplus i i - Tminus i i = J i)
    (hoff : ∀ i j, i ≠ j → Tplus i j = Tminus i j) :
    cauchyContourAssemble Tplus - cauchyContourAssemble Tminus = cauchyContourDiag J := by
  classical
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro i
  simp only [sub_apply, PiLp.sub_apply,
    cauchyContourAssemble_apply, cauchyContourDiag_apply]
  rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i]
  · exact DFunLike.congr_fun (hdiag i) (f.ofLp i)
  · intro j hji
    rw [hoff i j hji.symm, sub_self]

/-- On physical data fixed by the piecewise projections the jump is exactly
the identity. This also specializes to unextended summands with Jᵢ = Id. -/
theorem cauchyContourAssemble_jump_supported (Tplus Tminus : CauchyContourBlocks E)
    (J : ∀ i, E i →L[ℂ] E i)
    (hdiag : ∀ i, Tplus i i - Tminus i i = J i)
    (hoff : ∀ i j, i ≠ j → Tplus i j = Tminus i j)
    (f : CauchyContourL2 E) (hf : ∀ i, J i (f.ofLp i) = f.ofLp i) :
    (cauchyContourAssemble Tplus - cauchyContourAssemble Tminus) f = f := by
  rw [cauchyContourAssemble_jump Tplus Tminus J hdiag hoff]
  exact PiLp.ext fun i => (cauchyContourDiag_apply J f i).trans (hf i)

end Assembly


section FiniteArcs

variable {ι : Type*} [Fintype ι] {γ v : ι → ℝ → ℂ} {κ L : ι → ℝ}

abbrev CauchyFiniteArcContourL2 (ι : Type*) :=
  CauchyContourL2 (fun _ : ι => CauchyArcL2)

/-- The diagonal blocks use the verified curved normal operators, with each
piece parametrized in its oriented direction. Displaced off-diagonal blocks
are supplied separately; their limit at h = 0 need not be their own value there. -/
noncomputable def cauchyFiniteArcContourBlocks
    (D : ∀ i, CauchyArcData (γ i) (v i) (κ i) (L i))
    (O : ℝ → ℝ → ι → ι → CauchyArcOp) (τ h : ℝ) :
    CauchyContourBlocks (fun _ : ι => CauchyArcL2) := by
  classical
  exact fun i j => if i = j then cauchyArcNormalOp (D i) 1 τ h else O τ h i j

/-- At the boundary the diagonal keeps its normal-side value, while the
off-diagonal operator is the same on both sides. -/
noncomputable def cauchyFiniteArcContourBoundary
    (D : ∀ i, CauchyArcData (γ i) (v i) (κ i) (L i))
    (T : ι → ι → CauchyArcOp) (τ : ℝ) :
    CauchyContourOp (fun _ : ι => CauchyArcL2) :=
  cauchyContourAssemble (cauchyFiniteArcContourBlocks D (fun _ _ => T) τ 0)

/-- Componentwise displaced off-diagonal strong convergence suffices:
the needed diagonal convergence is already a theorem. -/
theorem cauchyFiniteArcContour_strongLimit
    (D : ∀ i, CauchyArcData (γ i) (v i) (κ i) (L i))
    (O : ℝ → ℝ → ι → ι → CauchyArcOp) (T : ι → ι → CauchyArcOp) (τ : ℝ)
    (hoff : ∀ i j, i ≠ j → ∀ x : CauchyArcL2,
      Tendsto (fun h => O τ h i j x) (𝓝[>] (0 : ℝ)) (𝓝 (T i j x)))
    (f : CauchyFiniteArcContourL2 ι) :
    Tendsto (fun h => cauchyContourAssemble (cauchyFiniteArcContourBlocks D O τ h) f)
      (𝓝[>] (0 : ℝ)) (𝓝 (cauchyFiniteArcContourBoundary D T τ f)) := by
  apply cauchyContourAssemble_strongLimit
  intro i j x
  by_cases hij : i = j
  · subst j
    simpa only [cauchyFiniteArcContourBlocks, ite_eq_left rfl, ite_true] using
      cauchyArcNormalOp_strongLimit (D i) 1 τ x
  · simpa only [cauchyFiniteArcContourBlocks, ite_eq_right hij] using hoff i j hij x

theorem cauchyFiniteArcContour_jump
    (D : ∀ i, CauchyArcData (γ i) (v i) (κ i) (L i)) (T : ι → ι → CauchyArcOp) :
    cauchyFiniteArcContourBoundary D T 1 - cauchyFiniteArcContourBoundary D T (-1) =
      cauchyContourDiag (fun i => cauchyArcL2Projection (L i)) := by
  apply cauchyContourAssemble_jump
  · intro i
    simpa only [cauchyFiniteArcContourBlocks, ite_eq_left rfl, ite_true, one_smul] using
      cauchyArcNormalOp_jump (D i) 1
  · intro i j hij
    simp only [cauchyFiniteArcContourBlocks, ite_eq_right hij]

/-- The diagonal jump is an exact identity only on the physical supported
summands, not on all artificial full-line extensions. -/
theorem cauchyFiniteArcContour_jump_supported
    (D : ∀ i, CauchyArcData (γ i) (v i) (κ i) (L i)) (T : ι → ι → CauchyArcOp)
    (f : CauchyFiniteArcContourL2 ι)
    (hf : ∀ i, ∀ᵐ s ∂(volume : Measure ℝ), s ∉ Icc 0 (L i) → f.ofLp i s = 0) :
    (cauchyFiniteArcContourBoundary D T 1 - cauchyFiniteArcContourBoundary D T (-1)) f = f := by
  rw [cauchyFiniteArcContour_jump D T]
  apply PiLp.ext
  intro i
  rw [cauchyContourDiag_apply]
  apply Lp.ext
  filter_upwards [cauchyArcL2Projection_ae (L i) (f.ofLp i), hf i] with s hP hfs
  change cauchyArcL2Projection (L i) (f.ofLp i) s = f.ofLp i s
  rw [hP]
  by_cases hs : s ∈ Icc 0 (L i)
  · exact indicator_of_mem hs _
  · rw [indicator_of_notMem hs, hfs hs]

theorem cauchyFiniteArcContour_minus_norm_le
    (D : ∀ i, CauchyArcData (γ i) (v i) (κ i) (L i)) (T : ι → ι → CauchyArcOp)
    {B C ρ : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hcard : (Fintype.card ι : ℝ) ≤ C / ρ)
    (hdiag : ∀ i, ‖cauchyArcNormalOp (D i) 1 (-1) 0‖ ≤ B)
    (hoff : ∀ i j, i ≠ j → ‖T i j‖ ≤ B) :
    ‖cauchyFiniteArcContourBoundary D T (-1)‖ ≤ C ^ 2 * B * (ρ ^ 2)⁻¹ := by
  apply cauchyContourAssemble_norm_le_scale _ hρ hB hcard
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [cauchyFiniteArcContourBlocks, ite_eq_left rfl, ite_true] using hdiag i
  · simpa only [cauchyFiniteArcContourBlocks, ite_eq_right hij] using hoff i j hij

/-- The actual target/source Cauchy row with the target cut off to its
physical support. The argument d is the signed target normal displacement. -/
noncomputable def cauchyFiniteArcContourPhysicalRow (γ v : ι → ℝ → ℂ)
    (L : ι → ℝ) (i j : ι) (d : ℝ) (x : CauchyArcL2) : ℝ → ℂ :=
  (Icc 0 (L i)).indicator fun s => ∫ t in Icc 0 (L j),
    (cauchyArcCauchyScale 1 *
      (v j t / (γ j t - γ i s - (d : ℂ) * Complex.I * v i s))) * x t

/-- If the supplied off-diagonal operators have their claimed physical
formulas, the assembled displaced row is the actual sum of the oriented
physical integrals. The diagonal physical formulas are unconditional here. -/
theorem cauchyFiniteArcContour_physical
    (D : ∀ i, CauchyArcData (γ i) (v i) (κ i) (L i))
    (O : ℝ → ℝ → ι → ι → CauchyArcOp) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1)
    {h : ℝ} (hh : 0 < h)
    (hoff : ∀ i j, i ≠ j → ∀ x : CauchyArcL2,
      (O τ h i j x : ℝ → ℂ) =ᵐ[volume] cauchyFiniteArcContourPhysicalRow γ v L i j (τ*h) x)
    (f : CauchyFiniteArcContourL2 ι) (i : ι) :
    ((cauchyContourAssemble (cauchyFiniteArcContourBlocks D O τ h) f).ofLp i : ℝ → ℂ) =ᵐ[volume]
      (fun s => ∑ j, cauchyFiniteArcContourPhysicalRow γ v L i j (τ*h) (f.ofLp j) s) := by
  rw [cauchyContourAssemble_apply]
  have hr (j : ι) :
      (cauchyFiniteArcContourBlocks D O τ h i j (f.ofLp j) : ℝ → ℂ) =ᵐ[volume]
        cauchyFiniteArcContourPhysicalRow γ v L i j (τ*h) (f.ofLp j) := by
    by_cases hij : i = j
    · subst j
      simpa only [cauchyFiniteArcContourBlocks, ite_eq_left rfl, ite_true,
        cauchyFiniteArcContourPhysicalRow, cauchyArcPhysicalNormalKernel] using
        cauchyArcNormalOp_physical (D i) hh 1 τ hτ (f.ofLp i)
    · simpa only [cauchyFiniteArcContourBlocks, ite_eq_right hij] using hoff i j hij (f.ofLp j)
  have he := eventuallyEq_sum (s := Finset.univ) fun j _ => hr j
  refine (Lp.coeFn_finsetSum _ _).trans (he.trans (Eventually.of_forall fun s => ?_))
  exact Finset.sum_apply s _ _

end FiniteArcs

end Nuttall.DeficitI
