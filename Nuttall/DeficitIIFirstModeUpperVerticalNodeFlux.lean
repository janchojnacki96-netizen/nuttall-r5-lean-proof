import Nuttall.DeficitIIFirstModeUpperCircleVerticalNodeEnvelope
import Nuttall.DeficitIIFirstModeUpperVerticalNodeInverseEnvelope
import Nuttall.DeficitIIFirstModeUpperCircleLocalDispatch
import Nuttall.DeficitIPhysicalTipHRowNorm
import Nuttall.DeficitICauchyEndpointSubpoleFlux

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix Matrix.Norms.Operator Interval

noncomputable section

set_option autoImplicit false

private theorem b72_row_coordinate_bound
    (S : Fin 2 → ℂ) (N : Mat) (k : Fin 2) :
    ‖(S ᵥ* N) k‖ ≤ (‖S 0‖+‖S 1‖)*‖N‖ := by

  have hrow : ‖Matrix.replicateRow (Fin 1) (S ᵥ* N)‖ =
      ∑ j : Fin 2, ‖(S ᵥ* N) j‖ :=
    Matrix.linfty_opNorm_replicateRow (ι := Fin 1) (S ᵥ* N)
  have he := hrow.symm.trans_le (physicalTip_row_mul_norm_le S N)

  exact (Finset.single_le_sum
    (fun j _ => norm_nonneg ((S ᵥ* N) j))
    (Finset.mem_univ k)).trans he

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual upper circle / vertical attachment.

    B70 bounds Y2, B71 bounds both inverses,
    B60 supplies the literal stopped dispatch.

    The node need not have a continuous H value.
    Closing arcs vanish with subpole exponent zero. -/
theorem firstMode_upper_vertical_node_H_and_flux
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r μ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    (c : Fin p → ℂ)
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (C : Chart G.Q (cartPoint a b)
      (G.F true) F₁ F₂
      (G.E true).chart.Z Z₁ 1)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hq : 0<q) (hu : 0<u) (hd : 0<d)
    (hTip : (G.E true).chart.tip=cartPoint a b)
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hOut : (G.E true).o=I)
    (hTube : ε^8<r)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hμ : 0<μ)
    (hAxis : μ*‖Z₁ 0‖≤(-Z₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8)<μ/G.Q.V)
    (hWidth : ε^8<d8AxisFixedWidth G.Q)
    (hLower :
      (G.E false).chart.tip.im≤
        ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper :
      ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im≤
        (G.E true).chart.tip.im)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (hSeparate : 2*ε^8<
      ‖(G.E true).chart.tip-
        (G.E false).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    {ι : Type*} {l : Filter ι}
    {rad α β : ι → ℝ} {arcSpan : ℝ}
    (pole : ℂ)
    (hPole : (G.E true).outRay 0≠pole)
    (hRadius : Tendsto rad l (𝓝 0))
    (hPositive : ∀ᶠ i in l, 0<rad i)
    (hSpan : ∀ᶠ i in l, abs (β i - α i) ≤ arcSpan)
    (hOff : ∀ᶠ i in l, ∀ θ∈uIoc (α i) (β i),
      circleMap ((G.E true).outRay 0) (rad i) θ
        ∉range (physicalMomentPoint a b χ)) :

    let w₀ := (G.E true).outRay 0
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c ell

    ∃ M : ℝ, 0≤M ∧
      (∀ᶠ z in 𝓝 w₀,
        z∉range (physicalMomentPoint a b χ) →
        ∀ k : Fin 2, ‖(H z).ofLp k‖≤M) ∧
      (∀ k : Fin 2,
        Tendsto
          (fun i => closingArcIntegral
            (fun z => (H z).ofLp k)
            w₀ pole (rad i) (α i) (β i))
          l (𝓝 0)) := by

  classical
  intro w₀ ell H

  have hb := HS.graph.height_pos

  have hρ : 0<ε^8 := by
    rw [←hRad true]
    exact (G.E true).ρ_pos

  have hw₀ : w₀=cartPoint a (b+ε^8) := by
    change (G.E true).outRay 0=_
    unfold CauchyLensEndpointAssemblyData.outRay
      cauchyCircleOutRay
    rw [hTip,hRad true,hOut]
    simp [cartPoint] <;> push_cast <;> ring

  have hCart (t : ℝ) :
      cartPoint a b+(t:ℂ)*I=cartPoint a (b+t) := by
    unfold cartPoint
    push_cast
    ring

  have hwNorm :
      ‖w₀-cartPoint a b‖=ε^8 := by
    rw [hw₀,←hCart,add_sub_cancel_left]
    rw [norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]

  have hCut : w₀∉curvedCut b χ := by
    intro hz
    have hi := hz.1.2
    rw [hw₀,cartPoint_im] at hi
    linarith only [hi,hρ]

  have hIm : w₀.im≠0 := by
    rw [hw₀,cartPoint_im]
    linarith only [hb,hρ]

  let φ := fun z =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  let PU := firstModeUpperCircleValue
    (q:ℝ) (ε^8) a b d χ (G.F true) φ

  let Ni := firstModeOuterModelInv a b d χ
  let Y₂ := firstModeY₂ q p a b d ε χ c

  -- B70: same literal Cauchy source.

  obtain ⟨_,A,hA,hY⟩ :=
    firstMode_upper_circle_vertical_node_envelope
      (q:=q) G c hb hd hTip (hRad true) hOut
      HS.graph.graph_cont
      ⟨HS.graph.left_end,HS.graph.right_end⟩ hI

  -- B71: both inverses and the actual none tag.

  obtain ⟨D,hD,hInv⟩ :=
    firstMode_upper_vertical_node_inverse_envelope
      (q:=q) (u:=u) (h:=h) (R:=R) (lam:=lam)
      G C HS hq hu hd hTip (hRad true) hOut
      hTube hρR hρS hμ hAxis hAngle

  -- The only remaining factors are the
  -- original exponential gauge and polynomial.

  let E := fun z =>
    physicalMellinOuterExponential
      a b u h R lam ε (q:ℝ) χ ell z

  let f := fun z => (kernelPolynomial c).eval z/E z

  have hG :=
    actual_curvedG_and_phase_analytic_nonreal_off_cut
      (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      hb hu HS.graph.graph_cont
      HS.graph.left_end HS.graph.right_end
      (fun y hy => (HS.graph.graph_value y hy).1)
      hCut hIm

  have hE : AnalyticAt ℂ E w₀ := by
    change AnalyticAt ℂ
      (fun z : ℂ => Complex.exp
        (((q:ℝ):ℂ)*
          (localG u h R lam ε z
            (rootSheet a u z (curvedRoot a b χ z))
            -ell/2))) w₀
    exact (analyticAt_const.mul
      (hG.1.sub analyticAt_const)).cexp'

  have hE₀ : E w₀≠0 :=
    Complex.exp_ne_zero _

  have hP : AnalyticAt ℂ (kernelPolynomial c).eval w₀ :=
    (AnalyticOnNhd.eval_polynomial
      (𝕜:=ℂ) (kernelPolynomial c)) w₀ (mem_univ _)

  have hf : ContinuousAt f w₀ :=
    (hP.div hE hE₀).continuousAt

  have hfCap : ∀ᶠ z in 𝓝 w₀,
      ‖f z‖≤‖f w₀‖+1 :=
    (hf.norm.eventually
      (Iio_mem_nhds
        (show ‖f w₀‖<‖f w₀‖+1 by linarith))).mono
          (fun _ hz => hz.le)

  have hECap : ∀ᶠ z in 𝓝 w₀,
      ‖E z‖≤‖E w₀‖+1 :=
    (hE.continuousAt.norm.eventually
      (Iio_mem_nhds
        (show ‖E w₀‖<‖E w₀‖+1 by linarith))).mono
          (fun _ hz => hz.le)

  let S := firstModeLensRow none
    q p a b u h R lam d ε χ c ell

  have hSform (z : ℂ) :
      S z=![f z,Y₂ z*E z] := by
    simp [S,firstModeLensRow,physicalSLensCoefficient,
      firstModeNormalizedRow,f,Y₂,E]

  let W₀ := (‖f w₀‖+1)+A*(‖E w₀‖+1)
  let M := W₀*D

  have hW₀ : 0≤W₀ := by
    dsimp only [W₀]
    positivity

  have hM : 0≤M :=
    mul_nonneg hW₀ hD

  -- B60: same stop, same physical node.
  -- No regularity of H at the node is needed.

  have C₀ : Chart G.Q (G.E true).chart.tip
      (G.F true) F₁ F₂
      (G.E true).chart.Z Z₁ 1 := by
    rw [hTip]
    exact C

  have hwCircle :
      ‖w₀-(G.E true).chart.tip‖=ε^8 := by
    rw [hTip]
    exact hwNorm

  have hρR' : ε^8<G.Q.R := by
    linarith only [hρ,hρR]

  have hDispatch :=
    firstMode_upper_circle_local_dispatch
      (q:=q) (p:=p) (a:=a) (b:=b)
      (u:=u) (h:=h) (R:=R) (lam:=lam)
      (d:=d) (ε:=ε)
      G χ c C₀ hρ hRad hρR' hWidth
      hLower hUpper hOrder hSeparate
      hUC hClip hwCircle

  have hBound : ∀ᶠ z in 𝓝 w₀,
      z∉range (physicalMomentPoint a b χ) →
      ∀ k : Fin 2, ‖(H z).ofLp k‖≤M := by

    filter_upwards [hY,hInv,hfCap,hECap,hDispatch]
      with z hzY hzInv hzF hzE hzDispatch

    intro hzOff k

    have hRow :
        ‖S z 0‖+‖S z 1‖≤W₀ := by
      rw [hSform z]
      change ‖f z‖+‖Y₂ z*E z‖≤W₀
      rw [norm_mul]
      exact add_le_add hzF
        (mul_le_mul (hzY hzOff) hzE
          (norm_nonneg _) hA)

    have hMul (N : Mat) (hN : ‖N‖≤D) :
        ‖(S z ᵥ* N) k‖≤M :=
      (b72_row_coordinate_bound (S z) N k).trans
        (mul_le_mul hRow hN (norm_nonneg _) hW₀)

    change
      H z =
        if ‖z-(G.E true).chart.tip‖<ε^8 then
          WithLp.toLp 2
            (firstModeLensRow
              (endpointCircleLensRegion true (G.F true z))
              q p a b u h R lam d ε χ c ell z
              ᵥ* (PU z)⁻¹)
        else WithLp.toLp 2
            (firstModeLensRow
              (endpointCircleLensRegion true (G.F true z))
              q p a b u h R lam d ε χ c ell z
              ᵥ* Ni z)
      at hzDispatch

    rw [hzInv.1] at hzDispatch
    rw [hzDispatch]

    split_ifs

    · exact hMul ((PU z)⁻¹) hzInv.2.1
    · exact hMul (Ni z) hzInv.2.2

  refine ⟨M,hM,hBound,?_⟩
  intro k

  -- Existing Part I closing-arc theorem.
  -- A bounded row is the sigma = 0 case.

  obtain ⟨δ,hδ,hBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hBound

  have hNear := hRadius.eventually
    (Iio_mem_nhds hδ)

  apply closingArcIntegral_tendsto_zero_at_node_of_subpole
    (H:=fun _ z => (H z).ofLp k)
    hPole hRadius hPositive
    (σ:=0) (K:=M) (by norm_num) hM hSpan

  filter_upwards [hNear,hPositive,hOff]
    with i hi hri hoff

  intro θ hθ

  have hDist :
      ‖circleMap w₀ (rad i) θ-w₀‖=rad i := by
    simpa only [mem_sphere,dist_eq_norm] using
      circleMap_mem_sphere w₀ hri.le θ

  have hMem :
      circleMap w₀ (rad i) θ∈ball w₀ δ := by
    rw [mem_ball,dist_eq_norm,hDist]
    exact hi

  simpa only [Real.rpow_zero,div_one] using
    hBall _ hMem (hoff θ hθ) k

end
end Nuttall.DeficitII


