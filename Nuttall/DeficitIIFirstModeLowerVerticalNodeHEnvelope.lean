import Nuttall.DeficitIIFirstModeLowerCircleVerticalNodeEnvelope
import Nuttall.DeficitIIFirstModeLowerVerticalNodeInverseEnvelope
import Nuttall.DeficitIIFirstModeLowerCircleLocalDispatch
import Nuttall.DeficitIPhysicalTipHRowNorm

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
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix Matrix.Norms.Operator Interval

noncomputable section

set_option autoImplicit false

private theorem b76_row_coordinate_bound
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
/-- Local exact lower H bound, using the original unreflected source row. -/
theorem firstMode_lower_vertical_node_H_envelope
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r μ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    (c : Fin p → ℂ)
    {FU₁ FU₂ FL₁ FL₂ ZU₁ ZL₁ : ℂ → ℂ}
    (CU : Chart G.Q (cartPoint a b) (G.F true) FU₁ FU₂
      (G.E true).chart.Z ZU₁ 1)
    (CL : Chart G.Q (cartPoint a (-b)) (G.F false) FL₁ FL₂
      (G.E false).chart.Z ZL₁ (-1))
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hq : 0<q) (hu : 0<u) (hd : 0<d)
    (hTipU : (G.E true).chart.tip=cartPoint a b)
    (hTipL : (G.E false).chart.tip=cartPoint a (-b))
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hOutU : (G.E true).o=I)
    (hOutL : (G.E false).o= -I)
    (hTube : ε^8<r)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hμ : 0<μ)
    (hAxis : μ*‖ZU₁ 0‖≤(-ZU₁ 0).re)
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
      ‖(G.E false).chart.tip-
        (G.E true).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c)) :

    let w₀ := (G.E false).outRay 0
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c ell

    ∃ M : ℝ, 0≤M ∧
      (∀ᶠ z in 𝓝 w₀,
        z∉range (physicalMomentPoint a b χ) →
        ∀ k : Fin 2, ‖(H z).ofLp k‖≤M) := by

  classical
  intro w₀ ell H

  have hb := HS.graph.height_pos

  have hρ : 0<ε^8 := by
    rw [←hRad false]
    exact (G.E false).ρ_pos

  have hw₀ : w₀=cartPoint a (-b-ε^8) := by
    change (G.E false).outRay 0=_
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
    rw [hTipL,hRad false,hOutL]
    simp [cartPoint] <;> push_cast <;> ring

  have hCart (t : ℝ) :
      cartPoint a (-b)+(t:ℂ)*I=cartPoint a (-b+t) := by
    unfold cartPoint
    push_cast
    ring

  have hwNorm : ‖w₀-cartPoint a (-b)‖=ε^8 := by
    have hw : w₀=cartPoint a (-b)+((-ε^8:ℝ):ℂ)*I := by
      rw [hCart,hw₀]; congr 1 <;> ring
    rw [hw,add_sub_cancel_left]
    rw [norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hρ]

  have hCut : w₀∉curvedCut b χ := by
    intro hz
    have hi := hz.1.1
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

  let PL := lowerParametrixReflection PU
  let Ni := firstModeOuterModelInv a b d χ
  let Y₂ := firstModeY₂ q p a b d ε χ c

  -- B75: same literal Cauchy source.

  obtain ⟨_,A,hA,hY⟩ :=
    firstMode_lower_circle_vertical_node_envelope
      (q:=q) G c hb hd hTipL (hRad false) hOutL
      HS.graph.graph_cont
      ⟨HS.graph.left_end,HS.graph.right_end⟩ hI

  -- B74: both inverses and the actual none tag.

  obtain ⟨D,hD,hInv⟩ :=
    firstMode_lower_vertical_node_inverse_envelope
      (q:=q) (u:=u) (h:=h) (R:=R) (lam:=lam)
      G CU CL HS hq hu hd hTipU hTipL hRad hOutU hOutL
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

  -- B64: same stop, same physical node.
  -- No regularity of H at the node is needed.

  have C₀ : Chart G.Q (G.E false).chart.tip
      (G.F false) FL₁ FL₂ (G.E false).chart.Z ZL₁ (-1) := by
    rw [hTipL]
    exact CL

  have hwCircle : ‖w₀-(G.E false).chart.tip‖=ε^8 := by
    rw [hTipL]
    exact hwNorm

  have hρR' : ε^8<G.Q.R := by
    linarith only [hρ,hρR]

  have hDispatch :=
    firstMode_lower_circle_local_dispatch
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
      (b76_row_coordinate_bound (S z) N k).trans
        (mul_le_mul hRow hN (norm_nonneg _) hW₀)

    change
      H z =
        if ‖z-(G.E false).chart.tip‖<ε^8 then
          WithLp.toLp 2
            (firstModeLensRow
              (endpointCircleLensRegion false (G.F false z))
              q p a b u h R lam d ε χ c ell z
              ᵥ* (PL z)⁻¹)
        else WithLp.toLp 2
            (firstModeLensRow
              (endpointCircleLensRegion false (G.F false z))
              q p a b u h R lam d ε χ c ell z
              ᵥ* Ni z)
      at hzDispatch

    rw [hzInv.1] at hzDispatch
    rw [hzDispatch]

    split_ifs

    · exact hMul ((PL z)⁻¹) hzInv.2.1
    · exact hMul (Ni z) hzInv.2.2


  exact ⟨M,hM,hBound⟩

end
end Nuttall.DeficitII
