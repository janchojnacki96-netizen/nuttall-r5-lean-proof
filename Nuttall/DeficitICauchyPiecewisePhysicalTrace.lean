import Nuttall.DeficitICauchyContourAssembly
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Compatibility of physical sectorwise traces with the piecewise Cauchy matrix

The singular diagonal is only required to converge strongly in L².
Off-diagonal physical rows may have only local pointwise convergence, with
a neighborhood depending on the target point. No globally bounded raw
displaced operator is presumed for touching pieces. Identification of the
actual geometric pieces and their sectorwise approach maps remains separate.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace Nuttall.DeficitI

/-- An L²-strong limit supplies one approach sequence with the same a.e.
pointwise limit of the physical representatives. Per-parameter a.e.
identities are intersected only along this countable sequence. -/
theorem cauchyStrongTrace_ae_approach {β : Type*} {l : Filter β}
    [l.NeBot] [l.IsCountablyGenerated] (D : β → CauchyArcL2) (d : β → ℝ → ℂ)
    (u : CauchyArcL2) (hD : Tendsto D l (𝓝 u))
    (hd : ∀ᶠ y in l, (D y : ℝ → ℂ) =ᵐ[volume] d y) :
    ∃ a : ℕ → β, Tendsto a atTop l ∧
      ∀ᵐ s ∂(volume : Measure ℝ), Tendsto (fun k => d (a k) s) atTop (𝓝 (u s)) := by
  obtain ⟨a, ha, hseq⟩ := (tendstoInMeasure_of_tendsto_Lp hD).exists_seq_tendsto_ae'
  have hall : ∀ᵐ s ∂(volume : Measure ℝ), ∀ k : ℕ,
      ((D (a k) : ℝ → ℂ) =ᵐ[volume] d (a k)) → D (a k) s = d (a k) s := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : (D (a k) : ℝ → ℂ) =ᵐ[volume] d (a k)
    · exact hk.mono fun _ he _ => he
    · exact ae_of_all _ fun _ he => (hk he).elim
  refine ⟨a,ha,?_⟩
  filter_upwards [hseq,hall] with s hdiag hs
  exact hdiag.congr' ((ha.eventually hd).mono fun k hk => hs k hk)

abbrev CauchyPaddedBlocks (ι : Type*) := CauchyContourBlocks (fun _ : ι => CauchyArcL2)

/-- The actual oriented integral from source piece j, evaluated at the
sectorwise target approach z y and zero-extended off the target support.
Arclength orientation is included in σ; split pieces share no artificial
extra factors in the normalized Cauchy kernel. -/
def cauchyPiecewisePhysicalBlockRow {ι β : Type*}
    (S : ι → Set ℝ) (γ v : ι → ℝ → ℂ) (σ : ι → ℂ)
    (z : β → ι → ℝ → ℂ) (f : CauchyFiniteArcContourL2 ι)
    (y : β) (i j : ι) : ℝ → ℂ :=
  (S i).indicator fun s => ∫ t in S j,
    (cauchyArcCauchyScale (σ j) * (v j t / (γ j t - z y i s))) * f.ofLp j t

/-- Data on the physical interior of a single target row. The filter
describes the actual sectorwise approach. All pointwise convergences in the
interior are relative to its restricted arclength measure. -/
structure CauchyPiecewiseRowTraceData {ι β : Type*} [Fintype ι]
    (S : Set ℝ) (i : ι) (l : Filter β) (V : β → ι → ℝ → ℂ)
    (P : β → ℝ → ℂ) (g : ℝ → ℂ) (T : CauchyPaddedBlocks ι)
    (f : CauchyFiniteArcContourL2 ι) : Prop where
  diagonal : ∃ D : β → CauchyArcL2,
    Tendsto D l (𝓝 (T i i (f.ofLp i))) ∧ (∀ᶠ y in l, (D y : ℝ → ℂ) =ᵐ[volume] V y i)
  off_diagonal : ∀ j, j ≠ i → ∀ᵐ s ∂(volume : Measure ℝ).restrict S,
    Tendsto (fun y => V y j s) l (𝓝 (T i j (f.ofLp j) s))
  partition : ∀ᵐ s ∂(volume : Measure ℝ).restrict S,
    ∀ᶠ y in l, P y s = ∑ j, V y j s
  actual_boundary : ∀ᵐ s ∂(volume : Measure ℝ).restrict S,
    Tendsto (fun y => P y s) l (𝓝 (g s))

section Compatibility

variable {ι β : Type*} [Fintype ι]

/-- At almost every target parameter the assembled operator is literally
the finite sum of its L² block representatives. -/
theorem cauchyPiecewiseAssemble_row_apply_ae (T : CauchyPaddedBlocks ι)
    (f : CauchyFiniteArcContourL2 ι) (i : ι) :
    ((cauchyContourAssemble T f).ofLp i : ℝ → ℂ) =ᵐ[volume]
      (fun s => ∑ j, T i j (f.ofLp j) s) := by
  rw [cauchyContourAssemble_apply]
  refine (Lp.coeFn_finsetSum _ _).trans (ae_of_all _ fun s => ?_)
  exact Finset.sum_apply s _ _

/-- The diagonal approach sequence supplied by strong L² convergence also
works for every off-diagonal row and for the actual sectorwise trace.
Only the identified interior is used, allowing touching cutoffs that
depend on the target parameter. -/
theorem cauchyPiecewisePhysical_row_ae {S : Set ℝ} {i : ι} {l : Filter β}
    [l.NeBot] [l.IsCountablyGenerated]
    {V : β → ι → ℝ → ℂ} {P : β → ℝ → ℂ} {g : ℝ → ℂ}
    {T : CauchyPaddedBlocks ι} {f : CauchyFiniteArcContourL2 ι}
    (H : CauchyPiecewiseRowTraceData S i l V P g T f) :
    g =ᵐ[volume.restrict S] ((cauchyContourAssemble T f).ofLp i : ℝ → ℂ) := by
  classical
  obtain ⟨D,hD,hrep⟩ := H.diagonal
  obtain ⟨a,ha,hA⟩ := cauchyStrongTrace_ae_approach D (fun y => V y i) _ hD hrep
  have hoff : ∀ᵐ s ∂(volume : Measure ℝ).restrict S, ∀ j, j ≠ i →
      Tendsto (fun y => V y j s) l (𝓝 (T i j (f.ofLp j) s)) := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : j = i
    · exact ae_of_all _ fun _ h => (h hj).elim
    · exact (H.off_diagonal j hj).mono fun _ ht _ => ht
  have hrow := (cauchyPiecewiseAssemble_row_apply_ae T f i).filter_mono
    (ae_mono (Measure.restrict_le_self (s := S)))
  filter_upwards [H.actual_boundary,H.partition,hA.filter_mono (ae_mono Measure.restrict_le_self),
    hoff,hrow] with s hs hp hd ho hr
  have hsum : Tendsto (fun k => ∑ j, V (a k) j s) atTop
      (𝓝 (∑ j, T i j (f.ofLp j) s)) := by
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    by_cases hj : j = i
    · subst j
      exact hd
    · exact (ho j hj).comp ha
  have he : (fun k => P (a k) s) =ᶠ[atTop] (fun k => ∑ j, V (a k) j s) := ha.eventually hp
  have hlim := hsum.congr' he.symm
  exact (tendsto_nhds_unique (hs.comp ha) hlim).trans hr.symm

/-- If each assembled block is supported on the target piece, then so is
the row, with the same physical set even in the padded full-line space. -/
theorem cauchyPiecewiseAssemble_row_supported (T : CauchyPaddedBlocks ι)
    (f : CauchyFiniteArcContourL2 ι) (i : ι) (S : Set ℝ)
    (h : ∀ j, ∀ᵐ s ∂(volume : Measure ℝ), s ∉ S → T i j (f.ofLp j) s = 0) :
    ∀ᵐ s ∂(volume : Measure ℝ), s ∉ S → (cauchyContourAssemble T f).ofLp i s = 0 := by
  filter_upwards [ae_all_iff.2 h, cauchyPiecewiseAssemble_row_apply_ae T f i] with s ha hr hs
  change (cauchyContourAssemble T f).ofLp i s = 0
  rw [hr]
  exact Finset.sum_eq_zero fun j _ => ha j hs

/-- The physical trace extended by zero equals the assembled row in
the entire ambient L² parameter space, not just on the interior. -/
theorem cauchyPiecewisePhysical_row_ae_padded {S : Set ℝ} (hS : MeasurableSet S)
    {i : ι} {l : Filter β} [l.NeBot] [l.IsCountablyGenerated]
    {V : β → ι → ℝ → ℂ} {P : β → ℝ → ℂ} {g : ℝ → ℂ}
    {T : CauchyPaddedBlocks ι} {f : CauchyFiniteArcContourL2 ι}
    (H : CauchyPiecewiseRowTraceData S i l V P g T f)
    (hout : ∀ j, ∀ᵐ s ∂(volume : Measure ℝ), s ∉ S → T i j (f.ofLp j) s = 0) :
    S.indicator g =ᵐ[volume] ((cauchyContourAssemble T f).ofLp i : ℝ → ℂ) := by
  have hr := (ae_restrict_iff' hS).1 (cauchyPiecewisePhysical_row_ae H)
  filter_upwards [hr, cauchyPiecewiseAssemble_row_supported T f i S hout] with s hin hout'
  by_cases hs : s ∈ S
  · rw [indicator_of_mem hs]
    exact hin hs
  · rw [indicator_of_notMem hs]
    exact (hout' hs).symm


/-- Compatibility for the explicit sum of normalized physical integrals.
Only diagonal displaced values are required to come from an L² family;
the raw off-diagonal rows retain their local pointwise interpretation. -/
theorem cauchyPiecewisePhysical_sum_boundary {i : ι} {l : Filter β}
    [l.NeBot] [l.IsCountablyGenerated] (S : ι → Set ℝ)
    (γ v : ι → ℝ → ℂ) (σ : ι → ℂ) (z : β → ι → ℝ → ℂ)
    (T : CauchyPaddedBlocks ι) (f : CauchyFiniteArcContourL2 ι)
    (D : β → CauchyArcL2) (g : ℝ → ℂ) (hD : Tendsto D l (𝓝 (T i i (f.ofLp i))))
    (hdiag : ∀ᶠ y in l, (D y : ℝ → ℂ) =ᵐ[volume]
      cauchyPiecewisePhysicalBlockRow S γ v σ z f y i i)
    (hoff : ∀ j, j ≠ i → ∀ᵐ s ∂(volume : Measure ℝ).restrict (S i),
      Tendsto (fun y => cauchyPiecewisePhysicalBlockRow S γ v σ z f y i j s) l
        (𝓝 (T i j (f.ofLp j) s)))
    (hg : ∀ᵐ s ∂(volume : Measure ℝ).restrict (S i),
      Tendsto (fun y => ∑ j, cauchyPiecewisePhysicalBlockRow S γ v σ z f y i j s) l (𝓝 (g s))) :
    g =ᵐ[volume.restrict (S i)] ((cauchyContourAssemble T f).ofLp i : ℝ → ℂ) := by
  refine cauchyPiecewisePhysical_row_ae (i := i) (l := l) (T := T) (f := f)
    (V := fun y j => cauchyPiecewisePhysicalBlockRow S γ v σ z f y i j)
    (P := fun y s => ∑ j, cauchyPiecewisePhysicalBlockRow S γ v σ z f y i j s) ?_
  exact ⟨⟨D,hD,hdiag⟩,hoff,ae_of_all _ fun _ => Eventually.of_forall fun _ => rfl,hg⟩

private theorem cauchyPiecewiseAssemble_jump_row_ae (Tplus Tminus : CauchyPaddedBlocks ι)
    (J : ι → CauchyArcOp) (f : CauchyFiniteArcContourL2 ι) (i : ι)
    (hdiag : ∀ i, Tplus i i - Tminus i i = J i)
    (hoff : ∀ i j, i ≠ j → Tplus i j = Tminus i j) :
    (fun s => (cauchyContourAssemble Tplus f).ofLp i s -
      (cauchyContourAssemble Tminus f).ofLp i s) =ᵐ[volume] (J i (f.ofLp i) : ℝ → ℂ) := by
  have H := DFunLike.congr_fun (cauchyContourAssemble_jump Tplus Tminus J hdiag hoff) f
  have hr : (cauchyContourAssemble Tplus f).ofLp i -
      (cauchyContourAssemble Tminus f).ofLp i = J i (f.ofLp i) := by
    simpa only [sub_apply, PiLp.sub_apply, cauchyContourDiag_apply] using
      congrArg (fun x : CauchyFiniteArcContourL2 ι => x.ofLp i) H
  have he := (Lp.coeFn_sub ((cauchyContourAssemble Tplus f).ofLp i)
    ((cauchyContourAssemble Tminus f).ofLp i)).symm
  rw [hr] at he
  exact he

/-- Raw physical traces from either real signed side match their respective
assembled rows and have exactly the diagonal jump on the target interior.
For supported data one can take the diagonal jump to be identity there. -/
theorem cauchyPiecewisePhysical_twoSided_jump {S : Set ℝ} {i : ι}
    {Vplus Vminus : ℝ → ι → ℝ → ℂ} {Pplus Pminus : ℝ → ℝ → ℂ}
    {gplus gminus : ℝ → ℂ} {Tplus Tminus : CauchyPaddedBlocks ι}
    {f : CauchyFiniteArcContourL2 ι} (J : ι → CauchyArcOp)
    (Hplus : CauchyPiecewiseRowTraceData S i (𝓝[>] (0 : ℝ)) Vplus Pplus gplus Tplus f)
    (Hminus : CauchyPiecewiseRowTraceData S i (𝓝[<] (0 : ℝ)) Vminus Pminus gminus Tminus f)
    (hdiag : ∀ i, Tplus i i - Tminus i i = J i)
    (hoff : ∀ i j, i ≠ j → Tplus i j = Tminus i j) :
    (gplus - gminus) =ᵐ[volume.restrict S] (J i (f.ofLp i) : ℝ → ℂ) := by
  have hp := cauchyPiecewisePhysical_row_ae Hplus
  have hm := cauchyPiecewisePhysical_row_ae Hminus
  exact (hp.sub hm).trans ((cauchyPiecewiseAssemble_jump_row_ae Tplus Tminus J f i hdiag hoff).filter_mono
    (ae_mono Measure.restrict_le_self))

/-- The two padded physical boundary functions differ by the original input
when the diagonal jump fixes that supported input. No full-line identity is
claimed for the artificial extensions off the physical target. -/
theorem cauchyPiecewisePhysical_twoSided_jump_padded_supported {S : Set ℝ} (hS : MeasurableSet S)
    {i : ι} {Vplus Vminus : ℝ → ι → ℝ → ℂ} {Pplus Pminus : ℝ → ℝ → ℂ}
    {gplus gminus : ℝ → ℂ} {Tplus Tminus : CauchyPaddedBlocks ι}
    {f : CauchyFiniteArcContourL2 ι} (J : ι → CauchyArcOp)
    (Hplus : CauchyPiecewiseRowTraceData S i (𝓝[>] (0 : ℝ)) Vplus Pplus gplus Tplus f)
    (Hminus : CauchyPiecewiseRowTraceData S i (𝓝[<] (0 : ℝ)) Vminus Pminus gminus Tminus f)
    (hdiag : ∀ i, Tplus i i - Tminus i i = J i)
    (hoff : ∀ i j, i ≠ j → Tplus i j = Tminus i j)
    (hplus_out : ∀ j, ∀ᵐ s ∂(volume : Measure ℝ), s ∉ S → Tplus i j (f.ofLp j) s = 0)
    (hminus_out : ∀ j, ∀ᵐ s ∂(volume : Measure ℝ), s ∉ S → Tminus i j (f.ofLp j) s = 0)
    (hfix : J i (f.ofLp i) = f.ofLp i) :
    (S.indicator gplus - S.indicator gminus) =ᵐ[volume] (f.ofLp i : ℝ → ℂ) := by
  have hp := cauchyPiecewisePhysical_row_ae_padded hS Hplus hplus_out
  have hm := cauchyPiecewisePhysical_row_ae_padded hS Hminus hminus_out
  have hj := cauchyPiecewiseAssemble_jump_row_ae Tplus Tminus J f i hdiag hoff
  rw [hfix] at hj
  exact (hp.sub hm).trans hj


/-- Square integrability of an identified physical representative follows
from the assembled row; it need not be assumed beforehand. -/
theorem cauchyPiecewisePhysical_row_memLp {S : Set ℝ} (hS : MeasurableSet S)
    {i : ι} {l : Filter β} [l.NeBot] [l.IsCountablyGenerated]
    {V : β → ι → ℝ → ℂ} {P : β → ℝ → ℂ} {g : ℝ → ℂ}
    {T : CauchyPaddedBlocks ι} {f : CauchyFiniteArcContourL2 ι}
    (H : CauchyPiecewiseRowTraceData S i l V P g T f)
    (hout : ∀ j, ∀ᵐ s ∂(volume : Measure ℝ), s ∉ S → T i j (f.ofLp j) s = 0) :
    MemLp (S.indicator g) 2 volume :=
  (memLp_congr_ae (cauchyPiecewisePhysical_row_ae_padded hS H hout)).2
    (Lp.memLp ((cauchyContourAssemble T f).ofLp i))

end Compatibility

end Nuttall.DeficitI
