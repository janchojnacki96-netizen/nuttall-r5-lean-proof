import Nuttall.DeficitICauchyTangentPairPointwise
import Nuttall.DeficitICauchyArcNormalTraces
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Abel

/-!
A bounded whole diagonal in the unchanged physical arclength. Only the
regular remainder uses square-integrable kernel estimates. The flat
block is the existing normalized Cauchy operator on a straight interval.
-/

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

structure CauchyWholeArcTangentData (γ v : ℝ → ℂ) (Λ L : ℝ) : Prop where
  lip_nonneg : 0 ≤ Λ
  length_nonneg : 0 ≤ L
  curveDeriv : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x
  tangent_cont : ContinuousOn v (Icc 0 L)
  unit : ∀ x ∈ Icc 0 L, ‖v x‖ = 1
  tangent_pair : ∀ p ∈ Icc 0 L, ∀ q ∈ Icc 0 L,
    ‖v q-v p‖ ≤ min (1/2) (Λ*|q-p|)

variable {γ v : ℝ → ℂ} {Λ L : ℝ}

/-- Total complex division is measurable. No geometric continuity
outside the closed arc, and no shortness, enters measurability. -/
theorem d8WholeArc_remainder_measurable
    (D : CauchyWholeArcTangentData γ v Λ L) (h : ℝ) :
    Measurable (cauchyArcRemainderKernel γ v L h) := by
  classical
  let g := (Icc 0 L).indicator γ
  let u := (Icc 0 L).indicator v
  have hz : ContinuousOn (0 : ℝ → ℂ) (Icc 0 L)ᶜ := continuousOn_const
  have cg : ContinuousOn γ (Icc 0 L) :=
    fun x hx => (D.curveDeriv x hx).continuousAt.continuousWithinAt
  have mg : Measurable g := by
    simpa only [g, Set.piecewise_eq_indicator] using cg.measurable_piecewise hz measurableSet_Icc
  have mu : Measurable u := by
    simpa only [u, Set.piecewise_eq_indicator] using D.tangent_cont.measurable_piecewise hz measurableSet_Icc
  have hS : MeasurableSet (cauchyArcSupport L) := by
    have he : cauchyArcSupport L = (Icc 0 L ×ˢ Icc 0 L) ∩ {x : ℝ × ℝ | x.2 = x.1}ᶜ := by
      ext x
      simp only [cauchyArcSupport, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_compl_iff,
        and_assoc]
    rw [he]
    exact (measurableSet_Icc.prod measurableSet_Icc).inter
      (isClosed_eq continuous_snd continuous_fst).measurableSet.compl
  have mz : Measurable (fun z : ℝ × ℝ => cauchyArcNormalZ (z.2-z.1) h) := by
    apply Continuous.measurable
    unfold cauchyArcNormalZ
    fun_prop
  have mden : Measurable (fun z : ℝ × ℝ => g z.2-g z.1-(h:ℂ)*Complex.I*u z.1) :=
    ((mg.comp measurable_snd).sub (mg.comp measurable_fst)).sub
      (measurable_const.mul (mu.comp measurable_fst))
  have me : Measurable (fun z : ℝ × ℝ => cauchyArcPhysicalError g u z.1 z.2 h) := by
    simpa only [cauchyArcPhysicalError, Pi.div_def, Pi.sub_def, Function.comp_def] using
      ((mu.comp measurable_snd).div mden).sub ((measurable_const (a := (1:ℂ))).div mz)
  have hEq : cauchyArcRemainderKernel γ v L h = cauchyArcRemainderKernel g u L h := by
    funext z
    by_cases hz : z ∈ cauchyArcSupport L
    · simp only [cauchyArcRemainderKernel, indicator_of_mem hz, cauchyArcPhysicalError, g, u,
        indicator_of_mem hz.1, indicator_of_mem hz.2.1]
    · simp only [cauchyArcRemainderKernel, indicator_of_notMem hz]
  rw [hEq]
  exact me.indicator hS

theorem d8WholeArc_remainder_row_sq
    (D : CauchyWholeArcTangentData γ v Λ L) (h s : ℝ) :
    Integrable (fun t : ℝ => ‖cauchyArcRemainderKernel γ v L h (s,t)‖^2) volume ∧
      (∫ t, ‖cauchyArcRemainderKernel γ v L h (s,t)‖^2) ≤ (3*(2*Λ))^2*L := by
  have hme : Measurable (fun t : ℝ => ‖cauchyArcRemainderKernel γ v L h (s,t)‖^2) :=
    ((d8WholeArc_remainder_measurable D h).comp (measurable_const.prodMk measurable_id)).norm.pow_const _
  let M : ℝ → ℝ := (Icc 0 L).indicator (fun _ => (3*(2*Λ))^2)
  have hM : Integrable M volume := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hpt (t : ℝ) : ‖cauchyArcRemainderKernel γ v L h (s,t)‖^2 ≤ M t := by
    by_cases hz : (s,t) ∈ cauchyArcSupport L
    · simp only [cauchyArcRemainderKernel, indicator_of_mem hz, M, indicator_of_mem hz.2.1]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (d8ArcPhysicalError_bounds_of_tangent_pair D.lip_nonneg hz.1 hz.2.1 hz.2.2
          D.curveDeriv D.unit D.tangent_pair h).2.2.1 _
    · simp only [cauchyArcRemainderKernel, indicator_of_notMem hz, norm_zero,
        zero_pow (by decide : 2 ≠ 0)]
      by_cases ht : t ∈ Icc 0 L
      · simpa only [M, indicator_of_mem ht] using sq_nonneg (3*(2*Λ))
      · simp only [M, indicator_of_notMem ht, le_refl]
  have hI : Integrable (fun t : ℝ => ‖cauchyArcRemainderKernel γ v L h (s,t)‖^2) volume := by
    refine hM.mono' hme.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt t
  refine ⟨hI, (integral_mono hI hM hpt).trans_eq ?_⟩
  change (∫ t, (Icc 0 L).indicator (fun _ => (3*(2*Λ))^2) t) = _
  rw [integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le D.length_nonneg, sub_zero, smul_eq_mul, mul_comm]

theorem d8WholeArc_remainder_exists
    (D : CauchyWholeArcTangentData γ v Λ L) (h : ℝ) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ 3*(2*Λ)*L ∧
      ∀ f, (T f : ℝ → ℂ) =ᵐ[volume] fun s =>
        ∫ t, cauchyArcRemainderKernel γ v L h (s,t) * f t := by
  have hout (s : ℝ) (hs : s ∉ Icc 0 L) (t : ℝ) : cauchyArcRemainderKernel γ v L h (s,t) = 0 :=
    indicator_of_notMem (fun hz : (s,t) ∈ cauchyArcSupport L => hs hz.1) _
  obtain ⟨T, hT, hrep⟩ := cauchyArc_regular_operator_of_row_sq
    (d8WholeArc_remainder_measurable D h) (mul_nonneg (sq_nonneg _) D.length_nonneg)
    D.length_nonneg hout (d8WholeArc_remainder_row_sq D h)
  refine ⟨T, hT.trans_eq ?_, hrep⟩
  have hΛ := D.lip_nonneg
  have hL := D.length_nonneg
  rw [show (3*(2*Λ))^2*L*L = (3*(2*Λ)*L)^2 by ring, Real.sqrt_sq (by positivity)]

def d8WholeArcRemainderOp (D : CauchyWholeArcTangentData γ v Λ L) (h : ℝ) : CauchyArcOp :=
  (d8WholeArc_remainder_exists D h).choose

theorem d8WholeArcRemainderOp_ae (D : CauchyWholeArcTangentData γ v Λ L)
    (h : ℝ) (f : CauchyArcL2) :
    (d8WholeArcRemainderOp D h f : ℝ → ℂ) =ᵐ[volume] fun s =>
      ∫ t, cauchyArcRemainderKernel γ v L h (s,t) * f t :=
  (d8WholeArc_remainder_exists D h).choose_spec.2 f

/-- The auxiliary unit-speed straight interval has the same arclength
support; its actual regular remainder vanishes, since its cap is zero. -/
theorem d8FlatArcData (hL : 0 ≤ L) :
    CauchyArcData (fun x : ℝ => (x : ℂ)) (fun _ => (1 : ℂ)) 0 L := by
  refine ⟨le_rfl, hL, by simp, ?_, ?_, by simp⟩
  · intro x hx
    simpa using ((hasDerivAt_id' x).ofReal_comp)
  · exact ⟨fun _ => 0, fun x hx => hasDerivAt_const x _, by simp⟩

def d8WholeArcNormalOp (D : CauchyWholeArcTangentData γ v Λ L) (σ : ℂ) (τ h : ℝ) :
    CauchyArcOp :=
  (cauchyArcL2Projection L).comp
    ((cauchyNormalOperator h (σ*(τ:ℂ)) σ).comp (cauchyArcL2Projection L)) +
    cauchyArcCauchyScale σ • d8WholeArcRemainderOp D (τ*h)

theorem d8WholeArcNormalOp_norm_le (D : CauchyWholeArcTangentData γ v Λ L)
    {σ : ℂ} (hσ : ‖σ‖ = 1) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (h : ℝ) :
    ‖d8WholeArcNormalOp D σ τ h‖ ≤ 1 + 3*(2*Λ)*L/(2*Real.pi) := by
  let P := cauchyArcL2Projection L
  let N : CauchyArcOp := cauchyNormalOperator h (σ*(τ:ℂ)) σ
  have hP : ‖P‖ ≤ 1 := cauchyArcL2Projection_norm_le L
  have hτ' : |τ| = 1 := by
    rcases hτ with h₁ | h₂
    · norm_num [h₁]
    · norm_num [h₂]
  have hN : ‖N‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun f => ?_)
    have H := cauchyNormalOperator_norm_le h (σ*(τ:ℂ)) σ f
    change ‖N f‖ ≤ 1*‖f‖
    simpa [N, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ, hτ'] using H
  have hFlat : ‖P.comp (N.comp P)‖ ≤ 1 := calc
    _ ≤ ‖P‖*(‖N‖*‖P‖) :=
      (ContinuousLinearMap.opNorm_comp_le P (N.comp P)).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le N P) (norm_nonneg P))
    _ ≤ 1*(1*1) := mul_le_mul hP (mul_le_mul hN hP (norm_nonneg P) (by norm_num))
      (mul_nonneg (norm_nonneg N) (norm_nonneg P)) (by norm_num)
    _ = 1 := by norm_num
  have hs : ‖cauchyArcCauchyScale σ‖ = (2*Real.pi)⁻¹ := by
    rw [cauchyArcCauchyScale, norm_div, hσ, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*Real.pi), one_div]
  change ‖P.comp (N.comp P) + cauchyArcCauchyScale σ • d8WholeArcRemainderOp D (τ*h)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hs, div_eq_inv_mul]
  exact add_le_add hFlat (mul_le_mul_of_nonneg_left
    (d8WholeArc_remainder_exists D (τ*h)).choose_spec.1 (by positivity))


theorem d8FlatArcRemainderOp_eq_zero (hL : 0 ≤ L) (h : ℝ) :
    cauchyArcRemainderOp (d8FlatArcData hL) h = 0 := by
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  simpa using cauchyArcRemainderOp_norm_le (d8FlatArcData hL) h

/-- The new block is the old exact straight-interval operator plus the
actual curved-minus-flat regular kernel, with the same orientation. -/
theorem d8WholeArcNormalOp_decomp (D : CauchyWholeArcTangentData γ v Λ L)
    (σ : ℂ) (τ h : ℝ) :
    d8WholeArcNormalOp D σ τ h =
      cauchyArcNormalOp (d8FlatArcData D.length_nonneg) σ τ h +
        cauchyArcCauchyScale σ • d8WholeArcRemainderOp D (τ*h) := by
  unfold d8WholeArcNormalOp cauchyArcNormalOp
  rw [d8FlatArcRemainderOp_eq_zero D.length_nonneg (τ*h)]
  apply ContinuousLinearMap.ext
  intro f
  simp only [add_apply, smul_apply, zero_apply, smul_zero, add_zero]

theorem d8WholeArcNormalOp_jump (D : CauchyWholeArcTangentData γ v Λ L) (σ : ℂ) :
    d8WholeArcNormalOp D σ 1 0 - d8WholeArcNormalOp D σ (-1) 0 =
      σ • cauchyArcL2Projection L := by
  let D₀ := d8FlatArcData D.length_nonneg
  calc
    _ = cauchyArcNormalOp D₀ σ 1 0 - cauchyArcNormalOp D₀ σ (-1) 0 := by
      simp only [d8WholeArcNormalOp_decomp, mul_zero]
      abel
    _ = _ := cauchyArcNormalOp_jump D₀ σ

end
end Nuttall.DeficitI
