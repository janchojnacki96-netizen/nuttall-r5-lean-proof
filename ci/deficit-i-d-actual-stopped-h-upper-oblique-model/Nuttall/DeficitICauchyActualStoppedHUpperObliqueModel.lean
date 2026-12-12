import Nuttall.DeficitICauchyActualStoppedHOutwardChart
import Nuttall.DeficitIPhysicalUpperObliqueLensLabels
import Nuttall.DeficitIPhysicalUpperObliqueShiftInactive
import Nuttall.DeficitIMellinActualLensRowIdentity

/-! Compare the actual stopped disk function with the already
checked canonical upper oblique continuations on both strict sides.
The stipulated point value on the artificial seam is not used. -/

namespace Nuttall.DeficitI

open Complex Set Filter Metric TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
open OuterLog OuterModel LowerEndpointGraph PhysicalPhaseAdapter CurvedRoot CurvedQuarterRoot
open SzegoInfinity SzegoRegularizedTrace Airy Airy.Saddle
open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

private theorem actualUpperOblique_sector_eq
    (upper side : Bool) {l : ℂ}
    (hSign : if upper then 0<l.arg else l.arg<0)
    (hSide : physicalUpperObliqueOpenSide upper side l) :
    d7CircleTableSector l.arg =
      (if side then (if upper then Ray.upperOblique else Ray.lowerOblique).plusSide
        else (if upper then Ray.upperOblique else Ray.lowerOblique).minusSide) := by
  have hα : 0<2*Real.pi/3 := by linarith only [Real.pi_pos]
  cases upper <;> cases side
  · change l.arg<0 at hSign
    change -(2*Real.pi/3)<l.arg at hSide
    simp [d7CircleTableSector,not_lt_of_gt hSide,hSign,Ray.minusSide]
  · change l.arg<0 at hSign
    change l.arg< -(2*Real.pi/3) at hSide
    simp [d7CircleTableSector,hSide,Ray.plusSide]
  · change 0<l.arg at hSign
    change 2*Real.pi/3<l.arg at hSide
    have hN : ¬ l.arg< -(2*Real.pi/3) := by linarith only [hSign,hα]
    simp [d7CircleTableSector,hN,not_lt_of_gt hSign,not_lt_of_gt hSide,Ray.minusSide]
  · change 0<l.arg at hSign
    change l.arg<2*Real.pi/3 at hSide
    have hN : ¬ l.arg< -(2*Real.pi/3) := by linarith only [hSign,hα]
    simp [d7CircleTableSector,hN,not_lt_of_gt hSign,hSide,Ray.plusSide]

set_option maxHeartbeats 2600000 in
theorem d8ActualStoppedH_upperOblique_eq_canonical_on_strict_sides
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool→ℂ→ℂ) {q p : ℕ} (hq : 0<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (a b u h R lam ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    {Z Z₁ : ℂ→ℂ} {w : ℂ}
    (C : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) Z Z₁ 1)
    (hw : w∈ball (cartPoint a b) Q.R) (hModel : F true w∈ball (0:ℂ) Q.S)
    (hSlit : F true w∈slitPlane)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (hIn : ‖w-(E true).chart.tip‖<(E true).ρ)
    (hOther : (E false).ρ<‖w-(E false).chart.tip‖)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y)
    (upper : Bool) (hAngle : (F true w).arg=(if upper then 2*Real.pi/3 else -(2*Real.pi/3))) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let ray := if upper then Ray.upperOblique else Ray.lowerOblique
    let ζ := fun l : ℂ => (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun l => weightLog d (Z l)
    let t := fun l => Complex.exp (Glog l/2)
    let f := fun l => Complex.exp (Glog l)
    let N := fun l => outerModel (szegoInfinity a b χ (deriv χ) (weightLog d))
      (curvedGamma a b χ (Z l)) (szegoFunction a b χ (deriv χ) (weightLog d) (Z l))
    let P := fun (side : Bool) l =>
      N l * d7Weight (t l) * d7B0Inverse (ζ l) (ζ l).arg *
      physicalAiryMatrix (ζ l) (if side then ray.plusSide else ray.minusSide) *
      d7RightInverse (ζ l) (ζ l).arg * d7WeightInverse (t l)
    let G := fun l => localG u h R lam ε (Z l)
      (rootSheet a u (Z l) (curvedRoot a b χ (Z l)))
    let φ := fun l => phaseWithRoot a u h R lam ε (Z l) (curvedRoot a b χ (Z l))
    let Y := fun l => physicalHomogeneousY c a b χ q τ d (Z l)
    let Sraw := fun l => Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalUpperDiskLensRegion l) q ell (G l) (f l) (φ l) (Y l 0) (Y l 1))
    128≤d*a →
    ∀ᶠ z in 𝓝 w, ∀ side : Bool, physicalUpperObliqueOpenSide upper side (F true z) →
      Matrix.replicateRow (Fin 1) (H z).ofLp = Sraw (F true z)*(P side (F true z))⁻¹ := by
  intro ε d H ray ζ Glog t f N P G φ Y Sraw hClear
  classical
  let A := cartPoint a b
  let chart := F true
  have hS₀ : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hR₀ : 0<Q.R := dist_nonneg.trans_lt (mem_ball.mp hw)
  have hFA : chart A = 0 := by
    simpa only [A,chart,C.zero] using C.right 0 (mem_closedBall_self hS₀.le)
  have hRef (x : ℝ) (hx : x∈Ioo 0 (2*ρ)) : 0<(chart (A+x•I)).re := by
    let z := A+x•I
    have hNorm : ‖z-A‖=x := by
      simp [z,Complex.real_smul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    have hz : z∈closedBall A Q.R := by
      rw [mem_closedBall,dist_eq_norm,hNorm]
      exact hx.2.le.trans hρR
    have hL := (convex_closedBall A Q.R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (C.forward v hv).1.hasDerivWithinAt)
      (fun v hv => (C.forward v hv).2.1) (mem_closedBall_self hR₀.le) hz
    change ‖chart z-chart A‖≤Q.U*‖z-A‖ at hL
    rw [hFA,sub_zero,hNorm] at hL
    have hZ : chart z∈closedBall (0:ℂ) Q.S := by
      rw [mem_closedBall,dist_zero_right]
      exact hL.trans ((mul_le_mul_of_nonneg_left hx.2.le Q.U_pos.le).trans hρS)
    have C' : Chart Q A chart (F₁ true) (F₂ true) Z Z₁ (sideSign true) := C
    exact (C'.outward_vertical_forward_re (tip:=true) hx.1
      (by simp [z,Complex.real_smul,sideSign]) hz hZ).2
  have hc : ContinuousAt chart w := (C.forward w (ball_subset_closedBall hw)).1.continuousAt
  have hChartN : ∀ᶠ z in 𝓝 w, chart z∈ball (0:ℂ) Q.S :=
    hc.eventually (isOpen_ball.mem_nhds hModel)
  have hPhaseN := hc.eventually (physical_upper_oblique_shift_inactive_eventually hSlit upper hAngle)
  have hNearSign : ∀ᶠ z in 𝓝 w, if upper then 0<(chart z).arg else (chart z).arg<0 := by
    have hArg : ContinuousAt (fun z => (chart z).arg) w := (Complex.continuousAt_arg hSlit).comp hc
    have hπ : 0<2*Real.pi/3 := by linarith only [Real.pi_pos]
    cases upper
    · have hNeg : (chart w).arg<0 := by simpa only [chart,hAngle,Bool.false_eq_true,if_false] using neg_lt_zero.mpr hπ
      exact hArg.eventually (Iio_mem_nhds hNeg)
    · have hPos : 0<(chart w).arg := by simpa only [chart,hAngle,if_true] using hπ
      exact hArg.eventually (Ioi_mem_nhds hPos)
  have hInN : ∀ᶠ z in 𝓝 w, ‖z-(E true).chart.tip‖<(E true).ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hIn)
  have hOtherN : ∀ᶠ z in 𝓝 w, (E false).ρ<‖z-(E false).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds hOther)
  filter_upwards [isOpen_ball.mem_nhds hw,hChartN,hPhaseN,hNearSign,hInN,hOtherN]
    with z hz hl hInactive hSign hzIn hzOther
  intro side hSide
  have hBack : Z (chart z)=z := C.left z (ball_subset_closedBall hz) (ball_subset_closedBall hl)
  have hW : ¬ physicalSameRadiusExitWedge chart A I 1 (2*ρ) z := by
    rintro ⟨v,hv,_,ha,hb⟩
    exact hInactive _ (hRef v hv) ⟨by simpa only [one_mul] using ha, by simpa only [one_mul] using hb⟩
  have hDecision : decide (physicalSameRadiusExitWedge chart A I 1 (2*ρ) z)=false := by simp [hW]
  have hSec := actualUpperOblique_sector_eq upper side hSign hSide
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hArg : (ζ (chart z)).arg=(chart z).arg :=
    Complex.arg_real_mul _ (Real.rpow_pos_of_pos hqR _)
  let φp := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  have hP : actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) chart φp z=P side (chart z) := by
    change d7ShiftExit (decide (physicalSameRadiusExitWedge chart A I 1 (2*ρ) z))
      (d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) z) (actualD7HalfWeightUnit d z)
        (d7CircleTableSector (chart z).arg) (ζ (chart z)) (chart z).arg) _=_
    rw [hDecision,hSec,← hArg]
    simp only [d7ShiftExit,Bool.false_eq_true,if_false]
    have hNv : (↑(actualD7OuterUnit a b d χ (deriv χ) z) :
        Matrix (Fin 2) (Fin 2) ℂ) = N (chart z) := by
      rw [(actualD7OuterUnit_value a b d χ (deriv χ) z).1]
      simp only [N,hBack]
    have hT : t (chart z)=Complex.exp (weightLog d z/2) := by
      simp only [t,Glog,hBack]
    have hFv : (↑(actualD7HalfWeightUnit d z) :
        Matrix (Fin 2) (Fin 2) ℂ) = d7Weight (t (chart z)) := by
      rw [hT] <;> rfl
    have hFi : (↑((actualD7HalfWeightUnit d z)⁻¹) :
        Matrix (Fin 2) (Fin 2) ℂ) = d7WeightInverse (t (chart z)) := by
      rw [hT] <;> rfl
    rw [d7PhysicalParametrix,hNv,hFv,hFi] <;> rfl
  have hLabel : endpointCircleLensRegion true (chart z)=physicalUpperDiskLensRegion (chart z) := by
    simp [endpointCircleLensRegion,physicalUpperDiskLensRegion,endpointLensUpper]
  have hRow := actualMellin_lensRow_eq_rawYUSRow hq τ hX
    (u:=u) (h:=h) (R:=R) (lam:=lam) c hRight hClear
    (physicalUpperDiskLensRegion (chart z)) ell z
  have hH := d8ActualStoppedH_inside E Q F q p a b u h R lam d ε ρ χ c ell true hzIn hzOther.le
  have hPhysical : (H z).ofLp =
      physicalMellinLensRow (endpointCircleLensRegion true (chart z)) q p a b u h R lam d ε χ c ell z ᵥ*
        (actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) chart φp z)⁻¹ := by
    simpa only [if_true,WithLp.ofLp_toLp] using congrArg (fun v : D8Row => v.ofLp) hH
  change Matrix.replicateRow (Fin 1) (H z).ofLp = Sraw (chart z)*(P side (chart z))⁻¹
  rw [hPhysical,hLabel,hP,hRow]
  ext i j
  simp only [Sraw,f,G,Glog,φ,Y,hBack] <;> rfl

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_upperOblique_eq_canonical_on_strict_sides
