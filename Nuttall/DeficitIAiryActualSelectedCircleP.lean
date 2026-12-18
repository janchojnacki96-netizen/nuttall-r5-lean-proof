import Nuttall.DeficitIAiryActualPairedCircleTrace
import Nuttall.DeficitILensActualCircleLocalClassifier
import Nuttall.DeficitIPhysicalUpperLowerRightPAnalytic
import Nuttall.DeficitIPhysicalUpperExitCommonHTrace
import Mathlib.Topology.Instances.Matrix

/-! The literal selected and shifted upper Airy P has one ordinary
germ at a regular physical circle point, on the same actual chart.
This is independent of S, H and Cauchy normal trace proofs. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
/-- Compose B's fixed-sector analytic P with the actual physical chart.
Both the Airy sector and the genuine same-radius exit flag are
constant in the ordinary local germ. The actual phase in the shift
is the same principal cubic on the same inverse chart. The old
auxiliary ray, the true vertical contact, and the two physical
oblique contacts are not included in this theorem. -/
theorem actualD7UpperCircleValue_continuousAt_regular
    {q ρ a b u h R lam ε d Xr δ Kmax Lcap M dlo dhi : ℝ}
    {χ : ℝ→ℝ} {Lc chart F₁ F₂ : ℂ→ℂ} {w : ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (DC : Chart Q (cartPoint a b) chart F₁ F₂ D.Z D.Z₁ 1)
    (hU : Q.U=(10/9:ℝ)*dhi) (hdhi : 0<dhi) (hC₁ : 2*dhi≤Q.C₁)
    (hq : 0<q) (hd : 0<d) (hρ : 0<ρ) (hρR : 2*ρ≤Q.R)
    (hρS : Q.U*(2*ρ)≤Q.S) (hCutρ : Q.C₁*ρ≤Q.S)
    (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hM : 1<M) (hCircle : ‖w-cartPoint a b‖=ρ) (hOff : w∉curvedCut b χ)
    (hAxis : ∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ))∈curvedCut b χ)
    (rExit : Bool→ℝ)
    (hExit : ∀ j, rExit j∈Icc 0 (Q.C₁*ρ) ∧
      ‖D.Z (lensRay j (rExit j))-cartPoint a b‖=ρ)
    (hOffExit : ∀ j, w ≠ D.Z (lensRay j (rExit j)))
    (hOld : (chart w).arg≠0) (hNew : w≠cartPoint a b+ρ•Complex.I) :
    let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ (D.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    ContinuousAt (actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ) w := by
  classical
  intro φ hBranch
  let A := cartPoint a b
  let field := actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ
  let inside (z : ℂ) := decide (physicalSameRadiusExitWedge chart A Complex.I 1 (2*ρ) z)
  let l₀ := chart w
  let sector := d7CircleTableSector l₀.arg
  let ζ (l : ℂ) := ((q^(2/3:ℝ):ℝ):ℂ)*l
  have hRadius : ρ<Q.R := by linarith only [hρ,hρR]
  obtain ⟨hlRad,hSlit,hPlus,hMinus,hArg⟩ :=
    actual_regular_circle_chart_guards D DC hU hdhi hC₁ hρ hRadius.le hCutρ
      hCircle hAxis hOff rExit hExit hOffExit
  have hGerm := actual_regular_circle_local_lens_germ true D DC hU hdhi hC₁ hρ
    hRadius hCutρ hCircle hAxis hOff rExit hExit hOffExit
  have hSector := d7CircleTableSector_eventually_const hArg hMinus hOld hPlus
  have hwR : w∈closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm,show ‖w-A‖=ρ from hCircle]
    exact hRadius.le
  have hChart : ContinuousAt chart w := (DC.forward w hwR).1.continuousAt
  have hl₀ : l₀∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact hlRad.le.trans hCutρ
  have hZl₀ : D.Z l₀=w := DC.left w hwR hl₀
  have hζSlit : ζ l₀∈Complex.slitPlane := by
    simpa [d7UpperModelPoint,ζ,l₀] using
      (d7Circle_upper_model_scaled_table_guards true hSlit hq).1
  have hRayOff (r : ℝ) (hr : r∈Ioo 0 (2*ρ)) : A+r•Complex.I∉curvedCut b χ := by
    intro H
    have hI : (A+r•Complex.I).im=b+r := by
      simp [A,Complex.add_im,Complex.real_smul,Complex.mul_im]
    have H' := H.1
    rw [hI] at H'
    linarith only [H'.2,hr.1]
  have hWedge := actual_circle_true_exit_wedge_eventually_const (u:=Complex.I) D DC hdhi hρ hρR hρS hSmall
    Complex.norm_I hCircle hAxis hRayOff hOff hOld hNew
  have hInside : ∀ᶠ z in 𝓝 w, inside z=inside w := by
    filter_upwards [hWedge] with z hz
    by_cases hp : physicalSameRadiusExitWedge chart A Complex.I 1 (2*ρ) w
    · have hZ : physicalSameRadiusExitWedge chart A Complex.I 1 (2*ρ) z := hz.2 hp
      simp [inside,hZ,hp]
    · have hZ : ¬ physicalSameRadiusExitWedge chart A Complex.I 1 (2*ρ) z :=
        fun H => hp (hz.1 H)
      simp [inside,hZ,hp]
  have hRadiusS : 0≤Q.S := (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le
  have hACut : A∈curvedCut b χ := by
    simpa only [Complex.ofReal_zero,neg_zero,D.zero] using hAxis 0 ⟨le_rfl,hRadiusS⟩
  have hTube : w∈physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist w (curvedCut b χ)<M*ρ
    have H := infDist_le_dist_of_mem hACut (x:=w)
    rw [dist_eq_norm,show ‖w-A‖=ρ from hCircle] at H
    exact H.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hM hρ)
  have hwClear : 128<d*w.re := by
    have H := (HT.tube_disk_pointwise w hTube w (mem_closedBall_self hρ.le)).1
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using H
  have hWeight : ContinuousAt (fun z => Complex.exp (weightLog d z)) w :=
    (weightLog_hasDerivAt hd hwClear.le).continuousAt.cexp
  let φm : ℂ→ℂ := fun z => -(4/3:ℂ)*Complex.exp (Complex.log (chart z)*(3/2:ℂ))
  have hφm : ContinuousAt φm w :=
    continuousAt_const.mul (((hChart.clog hSlit).mul continuousAt_const).cexp)
  have hφEq : φm =ᶠ[𝓝 w] φ := by
    filter_upwards [hGerm] with z hz
    have hlz : chart z∈closedBall (0:ℂ) Q.S := by
      rw [mem_closedBall,dist_zero_right]
      exact hz.2.1.le.trans hCutρ
    have h := hBranch _ ⟨hlz,hz.2.2.1⟩
    rw [hz.2.2.2.1,Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz.2.2.1)] at h
    exact h.symm
  have hφ : ContinuousAt φ w := hφm.congr hφEq
  let v (z : ℂ) := d7ExitCoefficient (Complex.exp (weightLog d z)) (φ z) q
  have hv : ContinuousAt v w := by
    unfold v d7ExitCoefficient
    exact hWeight.mul ((continuousAt_const.mul hφ).cexp)
  have hShear : ContinuousAt (fun z => d7ExitShear (v z)) w := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [d7ExitShear,hv,continuousAt_const]
  let base (l : ℂ) := d7PhysicalParametrix
    (actualD7OuterUnit a b d χ (deriv χ) (D.Z l))
    (actualD7HalfWeightUnit d (D.Z l)) sector (ζ l) (ζ l).arg
  have hBase : ContinuousAt base l₀ := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    have hOffAt : D.Z l₀∉curvedCut b χ := by rwa [hZl₀]
    have hClearAt : 128<d*(D.Z l₀).re := by rwa [hZl₀]
    have H := physical_upper_fixed_sector_P_entry_analyticAt (q:=q) sector hd hρ.le HT HS
      D hl₀ hζSlit hOffAt hClearAt i j
    change ContinuousAt (fun l => base l i j) l₀
    simpa only [base,ζ,actualD7PhysicalParametrix_value] using H.continuousAt
  have hP₀ : ContinuousAt (fun z => base (chart z)) w := by
    have H : Tendsto chart (𝓝 w) (𝓝 l₀) := hChart
    exact hBase.tendsto.comp H
  let fixed (z : ℂ) := d7ShiftExit (inside w) (base (chart z)) (v z)
  have hFixed : ContinuousAt fixed w := by
    cases h : inside w
    · simpa [fixed,d7ShiftExit,h] using hP₀
    · have H := hP₀.mul hShear
      change ContinuousAt (fun z => base (chart z)*d7ExitShear (v z)) w at H
      simpa [fixed,d7ShiftExit,h] using H
  have hEq : fixed =ᶠ[𝓝 w] field := by
    filter_upwards [hGerm,hSector,hInside] with z hz hsz hiz
    have hζarg : (ζ (chart z)).arg=(chart z).arg :=
      Complex.arg_real_mul _ (Real.rpow_pos_of_pos hq _)
    have hsz' : d7CircleTableSector (chart z).arg=sector := hsz
    have hP : D.Z (chart z)=z := hz.2.2.2.1
    change d7ShiftExit (inside w) (base (chart z)) (v z) =
      d7ShiftExit (inside z)
        (d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) z) (actualD7HalfWeightUnit d z)
          (d7CircleTableSector (chart z).arg) (ζ (chart z)) (chart z).arg) (v z)
    rw [hiz,hsz']
    unfold base
    rw [hP,hζarg]
  exact hFixed.congr hEq

/-- The existing D7 value-side unit and B's inverse-continuity
theorem give the ordinary inverse germ of that very field,
without a symbolically chosen replacement matrix inverse. -/
theorem actualD7UpperCircleValue_inverse_continuousAt_of_D7
    {q ρ κ ε c K W M a b d : ℝ} {χ χ' : ℝ→ℝ} {chart φ : ℂ→ℂ} {w : ℂ}
    (T : D7CircleTrace q ρ κ ε c K W M)
    (B : D7CircleBudget q ρ κ ε c K W M)
    (hValue : d7CircleUpper T=actualD7UpperCircleValue q ρ a b d χ χ' chart φ w)
    (hP : ContinuousAt (actualD7UpperCircleValue q ρ a b d χ χ' chart φ) w) :
    ContinuousAt (fun z => (actualD7UpperCircleValue q ρ a b d χ χ' chart φ z)⁻¹) w := by
  let P := actualD7UpperCircleValue q ρ a b d χ χ' chart φ
  have hUnit : IsUnit (P w) := by
    rw [show P w=d7CircleUpper T from hValue.symm]
    exact d7CircleUpper_isUnit T B
  have hdet : (P w).det≠0 := ((Matrix.isUnit_iff_isUnit_det (P w)).1 hUnit).ne_zero
  have ht : Tendsto P (𝓝 w) (𝓝 (P w)) := hP
  exact (physical_matrix_inverse_continuousAt hdet).tendsto.comp ht

end

#print axioms Nuttall.DeficitI.actualD7UpperCircleValue_continuousAt_regular
#print axioms Nuttall.DeficitI.actualD7UpperCircleValue_inverse_continuousAt_of_D7

end Nuttall.DeficitI
