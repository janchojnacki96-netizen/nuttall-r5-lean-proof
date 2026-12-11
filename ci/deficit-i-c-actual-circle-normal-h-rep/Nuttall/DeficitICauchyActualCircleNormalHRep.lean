import Nuttall.DeficitICauchyLensEndpointOffContour

/-! The scalar hNormal of the actual assembled Cauchy sum,
conditional only on the separate physical Cauchy representation
and the existing off-diagonal anchor tests. The target is the
actual native circle label, not an independently directed arc. -/
namespace Nuttall.DeficitI

open Set Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

set_option autoImplicit false

/-- Match the ordinary/native physical H normal limit with the
exact hNormal premise of cauchyActualNormalRow_eq_assembled.
The global oriented Cauchy representation remains explicit
and is used only off all actual source carriers. -/
theorem cauchyActualCircleNormalSum_of_H_rep
    {ι : Type*} [Fintype ι] (A : ι→CauchyAnalyticSource)
    (σ : ι→ℂ) (f : Fin 2→CauchyFiniteArcContourL2 ι)
    (i : ι) (F : CauchyLensEndpointAssemblyData) (j : Fin 24)
    (hA : A i=F.analyticSource (.inl j))
    (ε τ : ℝ) (hε : ε≠0) (hτ : τ≠0)
    (H : ℂ→Fin 2→ℂ) (g : ℝ→Fin 2→ℂ) (k : Fin 2)
    (hAnchors : ∀ l, l≠i → ∀ᵐ s ∂volume.restrict (A i).support,
      (A i).point s∉(A l).closedSource)
    (hRep : ∀ z∉⋃ l, (A l).closedSource,
      H z k=∑ l, (A l).apply (σ l) ((f k).ofLp l) z)
    (hNative : ∀ᵐ s ∂volume.restrict (F.support (.inl j)),
      Tendsto (fun t : ℝ => H (F.point (.inl j) s+
        (((ε*τ)*t:ℝ):ℂ)*Complex.I*F.velocity (.inl j) s))
        (𝓝[>] (0:ℝ)) (𝓝 (g s))) :
    ∀ᵐ s ∂volume.restrict (A i).support,
      Tendsto (fun t : ℝ => ∑ l, (A l).apply (σ l) ((f k).ofLp l)
        ((A i).point s+((((ε*τ)*t:ℝ):ℂ)*Complex.I)*(A i).tangent s))
        (𝓝[>] (0:ℝ)) (𝓝 (g s k)) := by
  have hSupp : (A i).support=F.support (.inl j) := by rw [hA,F.analyticSource_support]
  have hOwn : ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ t : ℝ, t≠0 →
        (A i).point s+(t:ℂ)*Complex.I*(A i).tangent s∉(A i).closedSource := by
    rw [hA]
    filter_upwards [ae_restrict_mem (F.analyticSource (.inl j)).support_measurable] with s hs
    exact fun t ht => F.analyticSource_diagonal_normal_avoid (.inl j) hs ht
  have hOff := cauchyFiniteSources_normal_eventuallyOffContour A (fun _ => ε) τ i hε hτ hOwn hAnchors
  have hNat' := hNative
  rw [←hSupp] at hNat'
  filter_upwards [ae_restrict_mem (A i).support_measurable,hOff,hNat'] with s hs hOffs hHs
  have hPoint : (A i).point s=F.point (.inl j) s := by
    rw [hA]
    exact F.analyticSource_point (.inl j) (hSupp ▸ hs)
  have hVel : (A i).tangent s=F.velocity (.inl j) s := by
    rw [hA]
    exact F.analyticSource_tangent (.inl j) (hSupp ▸ hs)
  let Z (t : ℝ) := (A i).point s+((((ε*τ)*t:ℝ):ℂ)*Complex.I)*(A i).tangent s
  have hHt : Tendsto (fun t : ℝ => H (Z t)) (𝓝[>] (0:ℝ)) (𝓝 (g s)) := by
    simpa only [Z,hPoint,hVel] using hHs
  have hProj : Tendsto (fun t : ℝ => H (Z t) k) (𝓝[>] (0:ℝ)) (𝓝 (g s k)) :=
    ((continuous_apply k).tendsto _).comp hHt
  have hEq : (fun t : ℝ => H (Z t) k) =ᶠ[𝓝[>] (0:ℝ)]
      (fun t : ℝ => ∑ l, (A l).apply (σ l) ((f k).ofLp l) (Z t)) := by
    filter_upwards [hOffs] with t ht
    exact hRep (Z t) ht
  exact hProj.congr' hEq

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.cauchyActualCircleNormalSum_of_H_rep
