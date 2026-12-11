import Nuttall.DeficitICauchyWholeArcNormalPhysical

/-! The regular difference goes to zero in operator norm. The
singular flat term only uses its existing strong convergence. -/

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology

noncomputable section

variable {γ v : ℝ → ℂ} {Λ L : ℝ}

private theorem d8WholeArcDifference_sq_le
    (D : CauchyWholeArcTangentData γ v Λ L) (h : ℝ) (z : ℝ × ℝ) :
    ‖cauchyArcNormalDifference γ v L h z‖^2 ≤
      (7*(2*Λ))^2 * cauchyArcNormalMajorant h (z.2-z.1) := by
  by_cases hz : z ∈ cauchyArcSupport L
  · have hb := (d8ArcPhysicalError_bounds_of_tangent_pair D.lip_nonneg
        hz.1 hz.2.1 hz.2.2 D.curveDeriv D.unit D.tangent_pair h).2.2.2
    simp only [cauchyArcNormalDifference, cauchyArcRemainderKernel, indicator_of_mem hz]
    calc
      _ ≤ (7*(2*Λ)*|h|/‖cauchyArcNormalZ (z.2-z.1) h‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb _
      _ = _ := by
        rw [div_pow, mul_pow, sq_abs, cauchyArcNormalZ_sq_norm, cauchyArcNormalMajorant]
        ring
  · simp only [cauchyArcNormalDifference, cauchyArcRemainderKernel, indicator_of_notMem hz,
      sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (cauchyArcNormalMajorant_nonneg _ _)

private theorem d8WholeArcDifference_row_sq
    (D : CauchyWholeArcTangentData γ v Λ L) (h s : ℝ) :
    Integrable (fun t : ℝ => ‖cauchyArcNormalDifference γ v L h (s,t)‖^2) volume ∧
      (∫ t : ℝ, ‖cauchyArcNormalDifference γ v L h (s,t)‖^2) ≤
        (7*(2*Λ))^2 * (4*|h|) := by
  have hm : Measurable (cauchyArcNormalDifference γ v L h) :=
    (d8WholeArc_remainder_measurable D h).sub (d8WholeArc_remainder_measurable D 0)
  have hf : Measurable (fun t : ℝ => ‖cauchyArcNormalDifference γ v L h (s,t)‖^2) :=
    (hm.comp (measurable_const.prodMk measurable_id)).norm.pow_const _
  have hg := cauchyArcNormalMajorant_integral_bound h
  have hp := measurePreserving_add_right (volume : Measure ℝ) (-s)
  have hg' : Integrable (fun t => cauchyArcNormalMajorant h (t-s)) volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (hp.integrable_comp hg.1.aestronglyMeasurable).2 hg.1
  have hmajor := hg'.const_mul ((7*(2*Λ))^2)
  have hbound := fun t => d8WholeArcDifference_sq_le D h (s,t)
  have hInt : Integrable (fun t : ℝ => ‖cauchyArcNormalDifference γ v L h (s,t)‖^2)
      volume :=
    hmajor.mono' hf.aestronglyMeasurable <| ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound t
  refine ⟨hInt, (integral_mono hInt hmajor hbound).trans ?_⟩
  rw [integral_const_mul, show (∫ t, cauchyArcNormalMajorant h (t-s)) =
      (∫ u, cauchyArcNormalMajorant h u) by
    simpa only [sub_eq_add_neg] using
      hp.integral_comp (MeasurableEquiv.addRight (-s)).measurableEmbedding
        (cauchyArcNormalMajorant h)]
  exact mul_le_mul_of_nonneg_left hg.2 (sq_nonneg _)

/-- The sole operator-norm convergence estimate is for the regular
remainder. The unchanged singular flat term is not Hilbert--Schmidt. -/
theorem d8WholeArcRemainderOp_diff_norm_le
    (D : CauchyWholeArcTangentData γ v Λ L) (h : ℝ) :
    ‖d8WholeArcRemainderOp D h - d8WholeArcRemainderOp D 0‖ ≤
      14*(2*Λ)*√(L*|h|) := by
  have hm : Measurable (cauchyArcNormalDifference γ v L h) :=
    (d8WholeArc_remainder_measurable D h).sub (d8WholeArc_remainder_measurable D 0)
  have hout (s : ℝ) (hs : s ∉ Icc 0 L) (t : ℝ) :
      cauchyArcNormalDifference γ v L h (s,t) = 0 := by
    have hz : (s,t) ∉ cauchyArcSupport L := fun ht => hs ht.1
    simp [cauchyArcNormalDifference, cauchyArcRemainderKernel, hz]
  obtain ⟨T, hT, hrep⟩ := cauchyArc_regular_operator_of_row_sq
    hm (mul_nonneg (sq_nonneg _) (by positivity)) D.length_nonneg hout
    (d8WholeArcDifference_row_sq D h)
  have he : d8WholeArcRemainderOp D h - d8WholeArcRemainderOp D 0 = T := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    change ((d8WholeArcRemainderOp D h f - d8WholeArcRemainderOp D 0 f : CauchyArcL2) :
      ℝ → ℂ) =ᵐ[volume] (T f : ℝ → ℂ)
    filter_upwards [Lp.coeFn_sub (d8WholeArcRemainderOp D h f) (d8WholeArcRemainderOp D 0 f),
      d8WholeArcRemainderOp_ae D h f, d8WholeArcRemainderOp_ae D 0 f, hrep f]
      with s hs hh h0 ht
    rw [hs, Pi.sub_apply, hh, h0, ht, ← integral_sub
      (d8WholeArc_remainder_integrable_mul D h s f)
      (d8WholeArc_remainder_integrable_mul D 0 s f)]
    simp only [cauchyArcNormalDifference, sub_mul]
  rw [he]
  refine hT.trans_eq ?_
  have hΛ := D.lip_nonneg
  rw [show (7*(2*Λ))^2*(4*|h|)*L = (14*(2*Λ))^2*(L*|h|) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 14*(2*Λ))]

theorem d8WholeArcRemainderOp_strongLimit
    (D : CauchyWholeArcTangentData γ v Λ L) (f : CauchyArcL2) :
    Tendsto (fun h => d8WholeArcRemainderOp D h f) (𝓝 0)
      (𝓝 (d8WholeArcRemainderOp D 0 f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun h : ℝ => 14*(2*Λ)*√(L*|h|)*‖f‖) := by fun_prop
  refine squeeze_zero' (g := fun h : ℝ => 14*(2*Λ)*√(L*|h|)*‖f‖)
    (Eventually.of_forall fun h => norm_nonneg _) ?_ ?_
  · refine Eventually.of_forall fun h => ?_
    change ‖(d8WholeArcRemainderOp D h - d8WholeArcRemainderOp D 0) f‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm _ f).trans <|
      mul_le_mul_of_nonneg_right (d8WholeArcRemainderOp_diff_norm_le D h) (norm_nonneg _)
  · simpa only [abs_zero, mul_zero, Real.sqrt_zero, zero_mul] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto

/-- Strong L² limits of the actual whole physical diagonal on both
normal sides. The same regular limit appears on both sides. -/
theorem d8WholeArcNormalOp_strongLimit
    (D : CauchyWholeArcTangentData γ v Λ L) (σ : ℂ) (τ : ℝ)
    (f : CauchyArcL2) :
    Tendsto (fun h => d8WholeArcNormalOp D σ τ h f) (𝓝[>] (0 : ℝ))
      (𝓝 (d8WholeArcNormalOp D σ τ 0 f)) := by
  have hf := cauchyArcNormalOp_strongLimit (d8FlatArcData D.length_nonneg) σ τ f
  have hr₀ : Tendsto (fun h : ℝ => τ*h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : Continuous (fun h : ℝ => τ*h) := by fun_prop
    simpa only [mul_zero] using
      ((hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds :
        Tendsto (fun h : ℝ => τ*h) (𝓝[>] (0 : ℝ)) (𝓝 (τ*0)))
  have hr := (d8WholeArcRemainderOp_strongLimit D f).comp hr₀
  have H := hf.add (hr.const_smul (cauchyArcCauchyScale σ))
  simpa only [d8WholeArcNormalOp_decomp, Function.comp_def, add_apply,
    smul_apply, mul_zero] using H

end
end Nuttall.DeficitI
