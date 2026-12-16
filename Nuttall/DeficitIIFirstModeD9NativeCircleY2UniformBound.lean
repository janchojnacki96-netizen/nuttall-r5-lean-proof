import Nuttall.DeficitIIFirstModeD9Y2NontipEnvelope
import Nuttall.DeficitIIFirstModeD9SmallCircleSlitGuards
import Nuttall.DeficitIIFirstModeD9NativeProbeFarBound
import Nuttall.DeficitIIFirstModeCircleActualRegularAE

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation
open CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open OuterReflection Airy Airy.Saddle LensEndpointAngles
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- One norm bound controls actual first-mode Y₂ samples on a native
circle cell. At a.e. center the sample misses the original source by
openness of its complement, while the ambient compact cover includes
all source contacts. No uniform sample index is needed. -/
theorem firstMode_native_circle_Y2_probes_uniform
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b d ε : ℝ} {χ χ₂ : ℝ → ℝ} (c : Fin p → ℂ)
    {Lc : Bool → ℂ → ℂ} {r S dl dh KD : Bool → ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (G.E t).chart.tip
      (Lc t) (r t) (S t) (dl t) (dh t) (KD t))
    (hFrames : Disjoint (G.E true).closedEnvelope (G.E false).closedEnvelope)
    (hδ : ∀ t, 0<dh t) (hC : ∀ t, 2*dh t≤G.Q.C₁)
    (hClip : ∀ t, G.Q.C₁*(G.E t).ρ≤S t)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hDX : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hd : 0<d) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,.inl cell))).count)
    (hTip : (G.E tip).chart.tip=d8CircleCenter a b tip)
    (hρb : (G.E tip).ρ<b)
    (hCut : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(G.E tip).chart.tip‖=(G.E tip).ρ}={z})
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (τ : ℝ) (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    let i : FirstModeArc G := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource G i
    ∃ B≥0, ∀ᵐ s ∂volume.restrict A.support, ∀ᶠ n in atTop,
      ‖firstModeY₂ q p a b d ε χ c (d10StoppedProbe circle kind τ (κ n) i s)‖≤B := by
  intro i A
  let Q := Metric.sphere (G.E tip).chart.tip (G.E tip).ρ
  let good := (range (physicalMomentPoint a b χ))ᶜ
  let Y := firstModeY₂ q p a b d ε χ c
  have hb : 0<b := (G.E tip).ρ_pos.trans hρb
  have hCenter : (G.E tip).chart.tip=cartPoint a (if tip then b else -b) := by
    rw [hTip]
    cases tip <;> apply Complex.ext <;>
      simp [d8CircleCenter,cauchyD8CircleCenter,cartPoint,Complex.mul_re,Complex.mul_im]
  have hLocal (w : ℂ) (hw : w∈Q) :
      ∃ M : ℝ, ∀ᶠ z in 𝓝 w, z∈good → ‖Y z‖≤M := by
    have hq : w∈Metric.sphere (cartPoint a (if tip then b else -b)) (G.E tip).ρ := by
      simpa only [Q,hCenter] using hw
    obtain ⟨hSlit,hUp,hDn⟩ :=
      firstMode_small_endpoint_sphere_slit_and_nontip tip (G.E tip).ρ_pos hρb hq
    obtain ⟨M,_,hM⟩ :=
      firstModeY₂_local_envelope_off_source_at_nontip c hb hd hχ hEnds hRight hDX hDC hD₂ hI hSlit hUp hDn
    exact ⟨M,hM⟩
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
