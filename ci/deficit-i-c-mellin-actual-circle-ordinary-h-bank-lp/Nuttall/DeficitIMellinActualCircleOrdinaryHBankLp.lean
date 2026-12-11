import Nuttall.DeficitIMellinActualCircleBankNorm
import Nuttall.DeficitIMellinCircleScalarEnvelope
import Nuttall.DeficitIAiryCircleOrdinaryHBankLp
import Nuttall.DeficitIAiryActualSelectedCircleP
import Nuttall.DeficitIAiryActualLowerCirclePReflection
import Nuttall.DeficitIMellinActualOuterInverseContinuity
import Nuttall.DeficitICauchyCircleRayGeometry
import Mathlib.Topology.Algebra.Polynomial

/-! Ordinary actual H-bank L²: all gauges, polynomial, Airy model
and D8 arclength use the same physical row and the same circle.
The open analytic input is the actual same-c Y₂ amplitude at
the original-source contacts, not a positivity or L² assumption. -/
namespace Nuttall.DeficitI

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate BigOperators

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
/-- Ordinary side values of the literal piecewise H belong to L²
on the actual D8 circle, once its same-source Y₂ amplitude is
bounded up to the omitted source contacts. The finite-angle data
and true D7 values are the independently verified P/S regular
inputs, for fixed physical circle parameters. -/
theorem actual_mellin_circle_ordinary_H_bank_memLp
    {n p : ℕ} (hn : 0<n) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ Kmax L MTube ρ κ c₀ K W M B₂ : ℝ}
    {χ : ℝ→ℝ} {chartUpper chartLower : ℂ→ℂ} (c : Fin p→ℂ) (ell : ℂ)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y)
    (hu : 0<u) (hρ : 0<ρ) (hρb : ρ<b) (hM : 1<MTube)
    (lower : Bool) (bad : Set ℝ) (hBad : bad.Finite) :
    let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hX)⁻¹
    let d := 4*(n:ℝ)*ε
    let turn := Ico (0:ℝ) (2*Real.pi)
    let good := turn \ bad
    let μ : Measure ℝ := ENNReal.ofReal ρ • volume.restrict turn
    let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
    let chart := if lower then chartLower else chartUpper
    let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) chartUpper φ
    let P := if lower then lowerParametrixReflection PU else PU
    let Pinv := fun z : ℂ => (P z)⁻¹
    let Ninv := physicalMellinOuterModelInv a b d χ
    let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion (!lower) (chart z))
      n p a b u h R lam d ε χ c ell z
    let inner := fun θ : ℝ => S (γ θ) ᵥ* Pinv (γ θ)
    let outer := fun θ : ℝ => S (γ θ) ᵥ* Ninv (γ θ)
    128≤d*a →
    PhysicalCutTubeClearance a δ Kmax d ρ MTube 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (MTube*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    D7CircleBudget (n:ℝ) ρ κ ε c₀ K W M →
    (∀ θ∈good,
      let v := γ θ
      let w := if lower then conj v else v
      v∉curvedCut b χ ∧ ContinuousAt S v ∧ ContinuousAt PU w ∧
        ∃ T : D7CircleTrace (n:ℝ) ρ κ ε c₀ K W M,
          T.Nu=actualD7OuterUnit a b d χ (deriv χ) w ∧
          T.Nl=actualD7OuterUnit a b d χ (deriv χ) (conj w) ∧
          d7CircleUpper T=PU w ∧ T.Pl=lowerParametrixReflection PU (conj w)) →
    (∀ θ∈good, ‖physicalMellinY₂ n p a b d ε χ c (γ θ)‖≤B₂) →
    MemLp inner 2 μ ∧ MemLp outer 2 μ := by
  intro ε d turn good μ γ chart φ PU P Pinv Ninv S inner outer hda HT HS B hReg hY₂
  let σ : ℝ := if lower then -1 else 1
  let A := cartPoint a (σ*b)
  have hσ : σ=1 ∨ σ= -1 := by cases lower <;> simp [σ]
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hn hX).1
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hnr) hε
  have hb : 0<b := hρ.trans hρb
  have hAcut : A∈curvedCut b χ := by
    change A.im∈Icc (-b) b ∧ A.re=χ A.im
    rw [show A.im=σ*b from cartPoint_im _ _,show A.re=a from cartPoint_re _ _]
    rcases hσ with hσ|hσ
    · rw [hσ,one_mul,HS.graph.right_end]
      exact ⟨⟨by linarith only [hb],le_rfl⟩,rfl⟩
    · rw [hσ,neg_one_mul,HS.graph.left_end]
      exact ⟨⟨le_rfl,by linarith only [hb]⟩,rfl⟩
  have hGuard (v : ℂ) (hv : ‖v-A‖=ρ) : 128≤d*v.re := by
    have hTube : v∈physicalCutTube (curvedCut b χ) (MTube*ρ) := by
      change infDist v (curvedCut b χ)<MTube*ρ
      have H := infDist_le_dist_of_mem hAcut (x:=v)
      rw [dist_eq_norm,hv] at H
      exact H.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hM hρ)
    have H := (HT.tube_disk_pointwise v hTube v (mem_closedBall_self hρ.le)).1
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using H.le
  have hγ : Continuous γ := by
    have H : Continuous (circleMap (0:ℂ) ρ) :=
      continuous_iff_continuousAt.2 fun θ => (hasDerivAt_circleMap (0:ℂ) ρ θ).continuousAt
    cases lower
    · change Continuous (fun t => cauchyD8CircleCenter a b+Complex.I*circleMap 0 ρ t)
      exact continuous_const.add (continuous_const.mul H)
    · change Continuous (fun t => cauchyD8CircleCenter a (-b)+(-Complex.I)*circleMap 0 ρ t)
      exact continuous_const.add (continuous_const.mul H)
  have hCenter (y : ℝ) : cauchyD8CircleCenter a y=cartPoint a y := by
    apply Complex.ext <;> simp [cauchyD8CircleCenter]
  have hCircle (θ : ℝ) : ‖γ θ-A‖=ρ := by
    cases lower
    · change ‖cauchyD8UpperCircle a b ρ θ-cartPoint a ((1:ℝ)*b)‖=ρ
      rw [one_mul,←hCenter]
      exact cauchyCirclePoint_norm_sub_center Complex.norm_I hρ.le _ _
    · change ‖cauchyD8LowerCircle a b ρ θ-cartPoint a ((-1:ℝ)*b)‖=ρ
      rw [neg_one_mul,←hCenter]
      exact cauchyCirclePoint_norm_sub_center (by simp : ‖-Complex.I‖=1) hρ.le _ _
  obtain ⟨Am,Ap,Bφ,hSc⟩ := exists_actual_mellin_scalar_caps_on_circle
    (χ:=χ) (h:=h) (R:=R) (lam:=lam) (ε:=ε) n ell hu hd hσ hρ hρb hGuard
  have hKc : IsCompact (sphere A ρ) := isCompact_sphere _ _
  have hPolyC : Continuous (fun w : ℂ => ‖(kernelPolynomial c).eval w‖) :=
    (kernelPolynomial c).continuous.norm
  obtain ⟨B₁,hPoly⟩ := hKc.bddAbove_image hPolyC.continuousOn
  let cap := (B₁*Am+B₂*Ap*(Bφ+1))*(K/ρ^(1/4:ℝ))
  have hY₀ (θ : ℝ) (hθ : θ∈good) :
      (ContinuousAt S (γ θ) ∧ ContinuousAt Pinv (γ θ) ∧ ContinuousAt Ninv (γ θ)) ∧
        ((∑ j, ‖inner θ j‖)≤2*max 0 cap ∧ (∑ j, ‖outer θ j‖)≤2*max 0 cap) := by
    let v := γ θ
    let w := if lower then conj v else v
    obtain ⟨hOff,hS,hPU,T,hNu,hNl,hPv,hPl⟩ := hReg θ hθ
    have hPi : ContinuousAt Pinv v := by
      cases lower
      · have H := actualD7UpperCircleValue_inverse_continuousAt_of_D7 T B hPv hPU
        simpa only [Pinv,P,w,Bool.false_eq_true,ite_false,PU] using H
      · have H := (actualD7LowerCircleValue_continuousAt_of_upper T B hPl hPU).2
        simpa only [Pinv,P,w,ite_true,Complex.conj_conj,PU] using H
    have hNi : ContinuousAt Ninv v :=
      (actual_mellin_outerModelInv_continuousAt_off_cut hd hρ.le HT HS hOff).1
    have hActualP : P v=(if lower then T.Pl else d7CircleUpper T) := by
      cases lower
      · simpa only [P,w,Bool.false_eq_true,ite_false] using hPv.symm
      · simpa only [P,w,ite_true,Complex.conj_conj] using hPl.symm
    have hActualU : actualD7OuterUnit a b d χ (deriv χ) v=(if lower then T.Nl else T.Nu) := by
      cases lower
      · simpa only [w,Bool.false_eq_true,ite_false] using hNu.symm
      · simpa only [w,ite_true,Complex.conj_conj] using hNl.symm
    have hActualN : Ninv v=(↑(if lower then T.Nl else T.Nu)⁻¹ : Mat) := by
      rw [←hActualU]
      exact (actualD7OuterUnit_value a b d χ (deriv χ) v).2.symm
    have hv : v∈sphere A ρ := by
      rw [mem_sphere,dist_eq_norm]
      exact hCircle θ
    have hPcap : ‖(kernelPolynomial c).eval v‖≤B₁ :=
      hPoly (mem_image_of_mem _ hv)
    obtain ⟨hAm,hAp,hBφ⟩ := hSc v (hCircle θ)
    obtain ⟨ho,hi⟩ :=
      actual_mellin_circle_bank_norm_bounds_of_sameY₂ hn t hX
        c ell v hRight (endpointCircleLensRegion (!lower) (chart v)) lower
        hda hPcap (hY₂ θ hθ) hAm hAp hBφ T B
    have hin : (∑ j, ‖inner θ j‖)≤2*cap := by
      change (∑ j, ‖(S v ᵥ* (P v)⁻¹) j‖)≤2*cap
      rw [hActualP]
      exact hi
    have hout : (∑ j, ‖outer θ j‖)≤cap := by
      change (∑ j, ‖(S v ᵥ* Ninv v) j‖)≤cap
      rw [hActualN]
      exact ho
    exact ⟨⟨hS,hPi,hNi⟩,hin.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)),
      hout.trans (by linarith only [le_max_left (0:ℝ) cap,le_max_right (0:ℝ) cap])⟩
  exact circle_ordinary_H_bank_memLp_of_sum_norm (C:=2*max 0 cap) hγ bad hBad
    (fun θ hθ => (hY₀ θ hθ).1) (fun θ hθ => (hY₀ θ hθ).2)

end

#print axioms Nuttall.DeficitI.actual_mellin_circle_ordinary_H_bank_memLp

end Nuttall.DeficitI
