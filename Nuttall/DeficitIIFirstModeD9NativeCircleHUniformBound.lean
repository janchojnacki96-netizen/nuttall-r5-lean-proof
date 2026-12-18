import Nuttall.DeficitIIFirstModeD9PhysicalCircleLocalEnvelope
import Nuttall.DeficitIIFirstModeD9NativeProbeFarBound
import Nuttall.DeficitIIFirstModeCircleActualRegularAE

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation
open CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open OuterReflection Airy Airy.Saddle LensEndpointAngles
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- Uniform eventual bounds for the full stopped Hilbert row on the
actual endpoint circle probes. The ambient envelope covers source
contacts, and almost every probe center avoids the original source. -/
theorem firstMode_native_circle_H_probes_uniform
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε ρ M Xr L η B K : ℝ} {χ χ₂ : ℝ → ℝ} {W : Set ℂ}
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (DC : Chart G.Q (cartPoint a b) (G.F true) F₁ F₂ (G.E true).chart.Z Z₁ 1)
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hq : 0<q) (hu : 0<u) (hd : 0<d)
    (hρ : 0<ρ) (hr : ρ<b) (hM : 1<M)
    (hρR : ρ ≤ G.Q.R) (hρS : G.Q.U*ρ ≤ G.Q.S)
    (hTips : ∀ t, (G.E t).chart.tip=cartPoint a (if t then b else -b))
    (hRad : ∀ t, (G.E t).ρ=ρ)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (c : Fin p → ℂ) (ell : ℂ)
    {Lc : Bool → ℂ → ℂ} {r S dl dh KD : Bool → ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (G.E t).chart.tip
      (Lc t) (r t) (S t) (dl t) (dh t) (KD t))
    (hFrames : Disjoint (G.E true).closedEnvelope (G.E false).closedEnvelope)
    (hδ : ∀ t, 0<dh t) (hC : ∀ t, 2*dh t≤G.Q.C₁)
    (hClip : ∀ t, G.Q.C₁*(G.E t).ρ≤S t)
    (hDX : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,.inl cell))).count)
    (hCut : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(G.E tip).chart.tip‖=(G.E tip).ρ}={z})
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (τ : ℝ) (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    let i : FirstModeArc G := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource G i
    ∃ B≥0, ∀ᵐ s ∂volume.restrict A.support, ∀ᶠ n in atTop,
      ‖firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell (d10StoppedProbe circle kind τ (κ n) i s)‖≤B := by
  intro i A
  let Q := Metric.sphere (G.E tip).chart.tip (G.E tip).ρ
  let good := (range (physicalMomentPoint a b χ))ᶜ
  let Y := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
  have hχ := HS.graph.graph_cont
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  have hTip : (G.E tip).chart.tip=d8CircleCenter a b tip := by
    rw [hTips tip]
    cases tip <;> apply Complex.ext <;>
      simp [d8CircleCenter,cauchyD8CircleCenter,cartPoint,Complex.mul_re,Complex.mul_im]
  have hρb : (G.E tip).ρ<b := (hRad tip).trans_lt hr
  have hLocal (w : ℂ) (hw : w∈Q) :
      ∃ V : ℝ, ∀ᶠ z in 𝓝 w, z∈good → ‖Y z‖≤V := by
    have hw' : ‖w-(G.E tip).chart.tip‖=ρ := by
      simpa only [Q,Metric.mem_sphere,dist_eq_norm,hRad tip] using hw
    obtain ⟨V,_,hV⟩ := firstMode_stopped_H_local_envelope_on_actual_circle G
      DC HS hq hu hd hρ hr hM hρR hρS hTips hRad hEven hDX hDC hD₂ c ell hI tip hw'
    exact ⟨V,hV⟩
  obtain ⟨B,hB,hEnv⟩ :=
    firstMode_compact_ambient_envelopes_uniform_on_probes (l:=(atTop : Filter ℕ))
      (show IsCompact Q from isCompact_sphere _ _) hLocal
  have hOpen : IsOpen good := (physicalMomentPoint_isClosed_range hχ hEnds).isOpen_compl
  refine ⟨B,hB,?_⟩
  have hReg := firstMode_native_circle_ae_off_source_and_internal
    (E:=G.E) (N:=G.N) (R:=G.R) D hFrames hδ hC hClip hEnds tip cell child
    hTip hρb.le hCut (levels:=(∅ : Set ℝ)) Set.finite_empty
  filter_upwards [hReg] with s hs
  have hPar : A.point s ∈ ((G.E tip).analyticSource (.inl cell)).closedSource :=
    (d8StoppedArcParents G.E G.N G.R i.1).source_subset_parent i.2 hs.2.1
  have hpQ : A.point s ∈ Q :=
    by simpa only [Q,Metric.mem_sphere,dist_eq_norm,Set.mem_setOf_eq] using
      (G.E tip).nativeCircle_closedSource_subset_sphere cell hPar
  let P := fun n => d10StoppedProbe circle kind τ (κ n) i s
  have hP : Tendsto P atTop (𝓝 (A.point s)) :=
    (firstMode_stopped_probe_tendsto G circle kind i τ s).comp hκ
  exact hEnv (A.point s) hpQ P hP (hP.eventually (hOpen.mem_nhds hs.2.2.1))

end
end Nuttall.DeficitII
