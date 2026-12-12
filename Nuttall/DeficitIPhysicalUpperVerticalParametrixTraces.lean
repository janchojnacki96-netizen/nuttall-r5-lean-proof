import Nuttall.DeficitIPhysicalUpperVerticalPhaseTrace
import Nuttall.DeficitIPhysicalOuterCommonTrace
import Nuttall.DeficitIPhysicalAiryTraceContinuity
import Nuttall.DeficitIAiryPhysicalInverseCompact
import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! Exact local model values along the west/east approaches through
the same actual inverse chart. The upper positive trace is the
shifted lower-right matrix, the negative trace is unshifted. No
continuity of the original Cauchy row across the ray is assumed. -/
namespace Nuttall.DeficitI

open Complex Filter Metric Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open scoped Matrix Topology
noncomputable section

private theorem physical_trace_exp_comp {g : ℂ → ℂ} {x : ℂ} (h : ContinuousAt g x) :
    ContinuousAt (fun z => Complex.exp (g z)) x := by
  have h₁ : Tendsto g (𝓝 x) (𝓝 (g x)) := h
  have h₂ : Tendsto Complex.exp (𝓝 (g x)) (𝓝 (Complex.exp (g x))) :=
    Complex.continuous_exp.continuousAt
  exact h₂.comp h₁

private theorem physical_trace_diag_pair {g h : ℂ → ℂ} {x : ℂ}
    (hg : ContinuousAt g x) (hh : ContinuousAt h x) :
    ContinuousAt (fun z => Matrix.diagonal (![g z,h z]:Fin 2 → ℂ)) x := by
  let v : ℂ → Fin 2 → ℂ := fun z => ![g z,h z]
  have hv : ContinuousAt v x := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact hg
    · exact hh
  have h₁ : Tendsto v (𝓝 x) (𝓝 (v x)) := hv
  have h₂ : Tendsto (Matrix.diagonal : (Fin 2 → ℂ) → Mat)
      (𝓝 (v x)) (𝓝 (Matrix.diagonal (v x))) :=
    continuous_id.matrix_diagonal.continuousAt
  exact h₂.comp h₁

private theorem physical_trace_exitShear_continuous : Continuous d7ExitShear := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

theorem physical_upper_vertical_P_neighborhood_data
    {a b u h R lam ε d q t M L η C G r s dlo dhi K : ℝ}
    {χ χ' : ℝ → ℝ} {U V W : Set ℂ} {Lchart : ℂ → ℂ} {l₀ : ℂ}
    (D : SzegoLocalTubeData a b M L η C G χ χ' (weightLog d) U V W)
    (Z : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (hu : 0 < u) (ht : 0 < t) (hq : 0 < q) (hl₀ : l₀ ∈ closedBall (0:ℂ) s)
    (hRe : 0 < l₀.re) (hIm : l₀.im < 0)
    (hVertical : Z.Z l₀ = cartPoint a (b+t)) (hTube : Z.Z l₀ ∈ U) :
    let w := Z.Z
    let ζ := fun l : ℂ => ((q^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun l => weightLog d (w l)
    let f := fun l => Complex.exp (Glog l)
    let Φ := fun l => phaseWithRoot a u h R lam ε (w l) (curvedRoot a b χ (w l))
    let Fplus := fun l => Matrix.diagonal (![Complex.exp (Glog l/2),
      Complex.exp (-(Glog l/2))]:Fin 2 → ℂ)
    let Fminus := fun l => Matrix.diagonal (![Complex.exp (-(Glog l/2)),
      Complex.exp (Glog l/2)]:Fin 2 → ℂ)
    let N := fun l => outerModel (SzegoInfinity.szegoInfinity a b χ χ' (weightLog d))
      (curvedGamma a b χ (w l)) (szegoFunction a b χ χ' (weightLog d) (w l))
    let P₀ := fun l => N l*Fplus l*d7B0Inverse (ζ l) (ζ l).arg*
      physicalAiryMatrix (ζ l) .lowerRight*d7RightInverse (ζ l) (ζ l).arg*Fminus l
    let c := fun l => d7ExitCoefficient (f l) (Φ l) q
    let rotate := fun θ : ℝ => l₀*Complex.exp ((θ:ℂ)*I)
    ContinuousAt P₀ l₀ ∧ ContinuousAt c l₀ ∧
    Tendsto (fun θ => d7ShiftExit true (P₀ (rotate θ)) (c (rotate θ)))
      (𝓝[>] (0:ℝ)) (𝓝 (P₀ l₀*d7ExitShear (c l₀))) ∧
    Tendsto (fun θ => d7ShiftExit false (P₀ (rotate θ)) (c (rotate θ)))
      (𝓝[<] (0:ℝ)) (𝓝 (P₀ l₀)) := by
  intro w ζ Glog f Φ Fplus Fminus N P₀ c rotate
  have hw : ContinuousAt w l₀ := (Z.analytic l₀ hl₀).continuousAt
  have hwLim : Tendsto w (𝓝 l₀) (𝓝 (w l₀)) := hw
  have hOff : w l₀ ∉ curvedCut b χ := by
    change Z.Z l₀ ∉ curvedCut b χ
    rw [hVertical]
    intro he
    have hi := he.1.2
    rw [cartPoint_im] at hi
    linarith
  have hN₀ := physicalOuterModel_local_continuousAt_offCut D hTube hOff
  have hN : ContinuousAt N l₀ := hN₀.comp (f := w) hw
  have hAlog : ContinuousAt (weightLog d) (w l₀) :=
    (D.analytic _ (D.tube_subset hTube)).continuousAt
  have hGlog : ContinuousAt Glog l₀ := hAlog.comp (f := w) hw
  have hf : ContinuousAt f l₀ := physical_trace_exp_comp hGlog
  have hHalf := hGlog.div_const (2:ℂ)
  have hFplus : ContinuousAt Fplus l₀ :=
    physical_trace_diag_pair (physical_trace_exp_comp hHalf) (physical_trace_exp_comp hHalf.neg)
  have hFminus : ContinuousAt Fminus l₀ :=
    physical_trace_diag_pair (physical_trace_exp_comp hHalf.neg) (physical_trace_exp_comp hHalf)
  have hφ₀ : ContinuousAt
      (fun x => phaseWithRoot a u h R lam ε x (curvedRoot a b χ x)) (w l₀) := by
    change ContinuousAt (fun x => phaseWithRoot a u h R lam ε x (curvedRoot a b χ x))
      (Z.Z l₀)
    rw [hVertical]
    exact (physical_upper_vertical_phase_common_nhds D.graph.height_pos hu ht
      D.graph.graph_cont D.graph.left_end D.graph.right_end (fun y hy => (D.graph.graph_value y hy).1)).2
  have hφ : ContinuousAt Φ l₀ := hφ₀.comp (f := w) hw
  have hc : ContinuousAt c l₀ := hf.mul
    (physical_trace_exp_comp (continuousAt_const.mul hφ))
  have hqpos : 0 < q^(2/3:ℝ) := Real.rpow_pos_of_pos hq _
  have hz : ContinuousAt ζ l₀ := continuousAt_const.mul continuousAt_id
  have hzs : ζ l₀ ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    change 0 < (((q^(2/3:ℝ):ℝ):ℂ)*l₀).re
    simpa [Complex.mul_re] using mul_pos hqpos hRe
  obtain ⟨hB,hT⟩ := physical_Airy_inverse_factors_continuousAt_principal hzs
  have hAiry : ContinuousAt (fun z => physicalAiryMatrix z .lowerRight) (ζ l₀) :=
    (physicalAiryMatrix_continuous_sector _).continuousAt
  have hP : ContinuousAt P₀ l₀ :=
    (((((hN.mul hFplus).mul (hB.comp (f := ζ) hz)).mul
      (hAiry.comp (f := ζ) hz)).mul (hT.comp (f := ζ) hz)).mul hFminus)
  have hE : ContinuousAt (fun l => d7ExitShear (c l)) l₀ :=
    physical_trace_exitShear_continuous.continuousAt.comp (f := c) hc
  have hRot₀ : rotate 0 = l₀ := by simp [rotate]
  have hRotC : Continuous rotate := by unfold rotate; fun_prop
  have hRot : Tendsto rotate (𝓝 (0:ℝ)) (𝓝 l₀) := by
    rw [← hRot₀]
    exact hRotC.continuousAt
  have hp : Tendsto (fun l => P₀ l*d7ExitShear (c l)) (𝓝 l₀)
      (𝓝 (P₀ l₀*d7ExitShear (c l₀))) := hP.mul hE
  have hm : Tendsto P₀ (𝓝 l₀) (𝓝 (P₀ l₀)) := hP
  refine ⟨hP,hc,?_⟩
  constructor
  · simpa [d7ShiftExit, Function.comp_def] using (hp.comp hRot).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  · simpa [d7ShiftExit, Function.comp_def] using (hm.comp hRot).mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (0:ℝ) ≤ 𝓝 0)

theorem physical_upper_vertical_P_rotational_traces
    {a b u h R lam ε d q t M L η C G r s dlo dhi K : ℝ}
    {χ χ' : ℝ → ℝ} {U V W : Set ℂ} {Lchart : ℂ → ℂ} {l₀ : ℂ}
    (D : SzegoLocalTubeData a b M L η C G χ χ' (weightLog d) U V W)
    (Z : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (hu : 0 < u) (ht : 0 < t) (hq : 0 < q) (hl₀ : l₀ ∈ closedBall (0:ℂ) s)
    (hRe : 0 < l₀.re) (hIm : l₀.im < 0)
    (hVertical : Z.Z l₀ = cartPoint a (b+t)) (hTube : Z.Z l₀ ∈ U) :
    let w := Z.Z
    let ζ := fun l : ℂ => ((q^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun l => weightLog d (w l)
    let f := fun l => Complex.exp (Glog l)
    let Φ := fun l => phaseWithRoot a u h R lam ε (w l) (curvedRoot a b χ (w l))
    let Fplus := fun l => Matrix.diagonal (![Complex.exp (Glog l/2),
      Complex.exp (-(Glog l/2))]:Fin 2 → ℂ)
    let Fminus := fun l => Matrix.diagonal (![Complex.exp (-(Glog l/2)),
      Complex.exp (Glog l/2)]:Fin 2 → ℂ)
    let N := fun l => outerModel (SzegoInfinity.szegoInfinity a b χ χ' (weightLog d))
      (curvedGamma a b χ (w l)) (szegoFunction a b χ χ' (weightLog d) (w l))
    let P₀ := fun l => N l*Fplus l*d7B0Inverse (ζ l) (ζ l).arg*
      physicalAiryMatrix (ζ l) .lowerRight*d7RightInverse (ζ l) (ζ l).arg*Fminus l
    let c := fun l => d7ExitCoefficient (f l) (Φ l) q
    let rotate := fun θ : ℝ => l₀*Complex.exp ((θ:ℂ)*I)
    Tendsto (fun θ => d7ShiftExit true (P₀ (rotate θ)) (c (rotate θ)))
      (𝓝[>] (0:ℝ)) (𝓝 (P₀ l₀*d7ExitShear (c l₀))) ∧
    Tendsto (fun θ => d7ShiftExit false (P₀ (rotate θ)) (c (rotate θ)))
      (𝓝[<] (0:ℝ)) (𝓝 (P₀ l₀)) := by
  exact (physical_upper_vertical_P_neighborhood_data D Z hu ht hq hl₀ hRe hIm hVertical hTube).2.2

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_vertical_P_rotational_traces
#print axioms Nuttall.DeficitI.physical_upper_vertical_P_neighborhood_data
