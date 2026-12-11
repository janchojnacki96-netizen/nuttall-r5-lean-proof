import Nuttall.DeficitICauchyParameterTransport
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact row transport between arclength measures and their original
weighted parameter measures. This transports a previously proved
operator, not a new block estimate. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace Nuttall.DeficitI

/-- Pull the source data back by its increasing parameter map and
push the target row to its arclength parameter. The source inverse
is used only where it is an inverse almost everywhere. No change in
the coefficient or the direction of integration is inserted. -/
theorem cauchyPhysicalRow_transport
    {μS μT νS νT : Measure ℝ} {pS qS qT : ℝ → ℝ}
    (hpS : MeasurePreserving pS μS νS) (hqS : MeasurePreserving qS νS μS)
    (hqT : MeasurePreserving qT νT μT)
    (hInv : ∀ᵐ t ∂νS, pS (qS t) = t)
    (K : ℝ → ℝ → ℂ) (hK : ∀ s, Measurable (K s))
    (T : Lp ℂ 2 μS →L[ℂ] Lp ℂ 2 μT)
    (hT : ∀ f : Lp ℂ 2 μS, (T f : ℝ → ℂ) =ᵐ[μT]
      fun s => ∫ t, K s t*f t ∂μS) :
    ∃ Q : Lp ℂ 2 νS →L[ℂ] Lp ℂ 2 νT,
      ‖Q‖ ≤ ‖T‖ ∧
      ∀ f : Lp ℂ 2 νS, (Q f : ℝ → ℂ) =ᵐ[νT]
        fun s => ∫ t, K (qT s) (qS t)*f t ∂νS := by
  let ES : Lp ℂ 2 νS →ₗᵢ[ℂ] Lp ℂ 2 μS := Lp.compMeasurePreservingₗᵢ ℂ pS hpS
  let ET : Lp ℂ 2 μT →ₗᵢ[ℂ] Lp ℂ 2 νT := Lp.compMeasurePreservingₗᵢ ℂ qT hqT
  let Q := ET.toContinuousLinearMap.comp (T.comp ES.toContinuousLinearMap)
  have hNorm : ‖Q‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    change ‖ET (T (ES f))‖ ≤ ‖T‖ * ‖f‖
    rw [ET.norm_map, ← ES.norm_map f]
    exact T.le_opNorm (ES f)
  refine ⟨Q,hNorm,?_⟩
  intro f
  have hsAE : (ES f : ℝ → ℂ) =ᵐ[μS] fun t => f (pS t) :=
    Lp.coeFn_compMeasurePreserving f hpS
  have htAE : (Q f : ℝ → ℂ) =ᵐ[νT] fun s => T (ES f) (qT s) :=
    Lp.coeFn_compMeasurePreserving (T (ES f)) hqT
  have hRows := hqT.quasiMeasurePreserving.ae_eq_comp (hT (ES f))
  filter_upwards [htAE,hRows] with s h1 h2
  change T (ES f) (qT s) = (∫ t, K (qT s) t*ES f t ∂μS) at h2
  change Q f s = T (ES f) (qT s) at h1
  rw [h1,h2]
  let F (t : ℝ) := K (qT s) t*f (pS t)
  have hFm : AEStronglyMeasurable F μS :=
    (hK (qT s)).aestronglyMeasurable.mul ((Lp.memLp (ES f)).aestronglyMeasurable.congr hsAE)
  calc
    _ = ∫ t, F t ∂μS :=
      integral_congr_ae (hsAE.mono fun t ht => congrArg (fun z : ℂ => K (qT s) t*z) ht)
    _ = ∫ t, F (qS t) ∂νS := by
      have hFm' : AEStronglyMeasurable F (Measure.map qS νS) := by
        rw [hqS.map_eq]
        exact hFm
      have H := integral_map hqS.measurable.aemeasurable hFm'
      rw [hqS.map_eq] at H
      exact H
    _ = _ := integral_congr_ae (hInv.mono fun t ht => by
      change K (qT s) (qS t)*f (pS (qS t)) = K (qT s) (qS t)*f t
      rw [ht])

end Nuttall.DeficitI
