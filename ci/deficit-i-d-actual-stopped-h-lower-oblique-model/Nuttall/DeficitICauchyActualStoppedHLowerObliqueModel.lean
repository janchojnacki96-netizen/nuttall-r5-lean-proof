import Nuttall.DeficitICauchyActualStoppedHOutwardChart
import Nuttall.DeficitIPhysicalUpperObliqueLensLabels
import Nuttall.DeficitIPhysicalUpperObliqueShiftInactive
import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIPhysicalLowerDiskLensExterior
import Nuttall.DeficitIActualInternalAiryInterfacesReflection
import Nuttall.DeficitIPhysicalUpperVerticalGSum

/-! Literal strict bank identities at a lower stopped-disk oblique.
Only P is reflected: the coefficient-indexed physical lower S row and
its normalization are unchanged. No value is asserted on the artificial seam. -/

namespace Nuttall.DeficitI

open Complex Set Filter Metric TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
open OuterLog OuterModel LowerEndpointGraph PhysicalPhaseAdapter CurvedRoot CurvedQuarterRoot
open SzegoInfinity SzegoRegularizedTrace Airy Airy.Saddle
open scoped Topology Matrix ComplexConjugate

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
/-- Only the common parametrix component: before the physical outgoing
shift, the literal upper matrix on either strict oblique side is the
canonical unshifted matrix. This also supplies the reflected lower P. -/
theorem actualD7UpperCircleValue_eq_canonical_near_oblique
    {Q : Scales} {F F₁ F₂ : Bool→ℂ→ℂ} {q : ℕ} (hq : 0<q)
    (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ)
    {Z Z₁ : ℂ→ℂ} {w : ℂ}
    (C : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) Z Z₁ 1)
    (hw : w∈ball (cartPoint a b) Q.R) (hModel : F true w∈ball (0:ℂ) Q.S)
    (hSlit : F true w∈slitPlane) (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (upper : Bool) (hAngle : (F true w).arg=(if upper then 2*Real.pi/3 else -(2*Real.pi/3))) :
    let ray := if upper then Ray.upperOblique else Ray.lowerOblique
    let ζ := fun l : ℂ => (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun l => weightLog d (Z l)
    let t := fun l => Complex.exp (Glog l/2)
    let N := fun l => outerModel (szegoInfinity a b χ (deriv χ) (weightLog d))
      (curvedGamma a b χ (Z l)) (szegoFunction a b χ (deriv χ) (weightLog d) (Z l))
    let P := fun (side : Bool) l =>
      N l * d7Weight (t l) * d7B0Inverse (ζ l) (ζ l).arg *
      physicalAiryMatrix (ζ l) (if side then ray.plusSide else ray.minusSide) *
      d7RightInverse (ζ l) (ζ l).arg * d7WeightInverse (t l)
    let φp := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    ∀ᶠ z in 𝓝 w, ∀ side : Bool, physicalUpperObliqueOpenSide upper side (F true z) →
      actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φp z=P side (F true z) := by
  intro ray ζ Glog t N P φp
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
  filter_upwards [isOpen_ball.mem_nhds hw,hChartN,hPhaseN,hNearSign]
    with z hz hl hInactive hSign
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

private theorem actualLowerOblique_circle_eq (l : ℂ) (hl : l∈slitPlane) :
    endpointCircleLensRegion false (conj l)=physicalLowerDiskLensRegion (conj l) := by
  have ha : (conj l).arg = -l.arg := by
    simp [Complex.arg_conj,Complex.slitPlane_arg_ne_pi hl]
  have hp : (2*Real.pi/3 < -l.arg) ↔ l.arg < -(2*Real.pi/3) := by
    constructor <;> intro h <;> linarith only [h]
  have hn : (-l.arg < -(2*Real.pi/3)) ↔ 2*Real.pi/3 < l.arg := by
    constructor <;> intro h <;> linarith only [h]
  simp only [endpointCircleLensRegion,physicalLowerDiskLensRegion,Complex.conj_conj,
    physicalUpperDiskLensRegion,ha,hp,hn]
  by_cases hm : l.arg < -(2*Real.pi/3)
  · have hN : ¬ 2*Real.pi/3 < l.arg := by linarith only [hm,Real.pi_pos]
    simp [hm,hN,endpointLensUpper]
  · by_cases hP : 2*Real.pi/3 < l.arg
    · simp [hm,hP,endpointLensUpper]
    · simp [hm,hP]

set_option maxHeartbeats 2600000 in
/-- The two strict sides of the existing canonical lower oblique germ
really use the original stopped H with the *lower* physical coefficient
row. The canonical side is tested in the reflected model chart, not
by silently equating the upper and lower physical evaluation points. -/
theorem d8ActualStoppedH_lowerOblique_eq_canonical_on_strict_sides
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool→ℂ→ℂ) {q p : ℕ} (hq : 0<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (a b u h R lam ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ)
    {Z Z₁ W W₁ : ℂ→ℂ} {w : ℂ}
    (CU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) Z Z₁ 1)
    (CL : Chart Q (cartPoint a (-b)) (F false) (F₁ false) (F₂ false) W W₁ (-1))
    (hInv : ∀ l∈ball (0:ℂ) Q.S, W (conj l)=conj (Z l))
    (hw : conj w∈ball (cartPoint a b) Q.R) (hModel : F true (conj w)∈ball (0:ℂ) Q.S)
    (hSlit : F true (conj w)∈slitPlane)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (hIn : ‖w-(E false).chart.tip‖<(E false).ρ)
    (hOther : (E true).ρ<‖w-(E true).chart.tip‖)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y)
    (upper : Bool)
    (hAngle : (F true (conj w)).arg=(if upper then 2*Real.pi/3 else -(2*Real.pi/3))) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let ray := if upper then Ray.upperOblique else Ray.lowerOblique
    let ζ := fun l : ℂ => (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun l => weightLog d (Z l)
    let t := fun l => Complex.exp (Glog l/2)
    let N := fun l => outerModel (szegoInfinity a b χ (deriv χ) (weightLog d))
      (curvedGamma a b χ (Z l)) (szegoFunction a b χ (deriv χ) (weightLog d) (Z l))
    let P := fun (side : Bool) l =>
      N l * d7Weight (t l) * d7B0Inverse (ζ l) (ζ l).arg *
      physicalAiryMatrix (ζ l) (if side then ray.plusSide else ray.minusSide) *
      d7RightInverse (ζ l) (ζ l).arg * d7WeightInverse (t l)
    let Zl := fun l : ℂ => conj (Z (conj l))
    let G := fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let f := fun z => Complex.exp (weightLog d z)
    let YL := physicalHomogeneousY c a b χ q τ d
    let Sl := fun l => Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalLowerDiskLensRegion l) q ell (G (Zl l)) (f (Zl l))
        (φ (Zl l)) (YL (Zl l) 0) (YL (Zl l) 1))
    let Pl := fun side l => d7Reflection false (P side (conj l))
    128≤d*a →
    ∀ᶠ z in 𝓝 w, ∀ side : Bool, physicalUpperObliqueOpenSide upper side (conj (F false z)) →
      Matrix.replicateRow (Fin 1) (H z).ofLp = Sl (F false z)*(Pl side (F false z))⁻¹ := by
  intro ε d ell H ray ζ Glog t N P Zl G φ f YL Sl Pl hClear
  classical
  have hCu : ContinuousAt (F true) (conj w) :=
    (CU.forward _ (ball_subset_closedBall hw)).1.continuousAt
  have hCj : Tendsto (conj : ℂ→ℂ) (𝓝 w) (𝓝 (conj w)) := Complex.continuous_conj.tendsto w
  have hLocal : ∀ᶠ z : ℂ in 𝓝 (conj w),
      z∈ball (cartPoint a b) Q.R ∧ F true z∈ball (0:ℂ) Q.S ∧ F true z∈slitPlane := by
    have hRnear : ∀ᶠ z : ℂ in 𝓝 (conj w), z∈ball (cartPoint a b) Q.R :=
      isOpen_ball.mem_nhds hw
    have hMnear : ∀ᶠ z : ℂ in 𝓝 (conj w), F true z∈ball (0:ℂ) Q.S :=
      hCu.eventually (isOpen_ball.mem_nhds hModel)
    have hSnear : ∀ᶠ z : ℂ in 𝓝 (conj w), F true z∈slitPlane :=
      hCu.eventually (Complex.isOpen_slitPlane.mem_nhds hSlit)
    filter_upwards [hRnear,hMnear,hSnear] with z hz hm hs
    exact ⟨hz,hm,hs⟩
  have hP₀ := actualD7UpperCircleValue_eq_canonical_near_oblique
    hq a b u h R lam d ε ρ χ CU hw hModel hSlit hρR hρS upper hAngle
  have hInN : ∀ᶠ z in 𝓝 w, ‖z-(E false).chart.tip‖<(E false).ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hIn)
  have hOtherN : ∀ᶠ z in 𝓝 w, (E true).ρ<‖z-(E true).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds hOther)
  filter_upwards [hCj.eventually hLocal,hCj.eventually hP₀,hInN,hOtherN]
    with z hz hP hzIn hzOther
  intro side hSide
  have hzR : conj z∈closedBall (cartPoint a b) Q.R := ball_subset_closedBall hz.1
  have hG : F false z=conj (F true (conj z)) :=
    actual_forward_chart_conj_of_common_model_inverse CU CL hInv hzR hz.2.1
  have hUp : conj (F false z)=F true (conj z) := by rw [hG,Complex.conj_conj]
  have hSideU : physicalUpperObliqueOpenSide upper side (F true (conj z)) := hUp ▸ hSide
  have hP' : actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ (conj z) =
      P side (F true (conj z)) := hP side hSideU
  have hBack : Zl (F false z)=z := by
    change conj (Z (conj (F false z)))=z
    rw [hUp,CU.left _ hzR (ball_subset_closedBall hz.2.1),Complex.conj_conj]
  have hPl : OuterReflection.lowerParametrixReflection
      (actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ) z =
      Pl side (F false z) := by
    unfold OuterReflection.lowerParametrixReflection
    change (actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ (conj z)).map conj =
      d7Reflection false (P side (conj (F false z)))
    rw [hUp,hP']
    simp [d7Reflection,d7ReflectionGauge,d7EntryConj]
  have hLabel : endpointCircleLensRegion false (F false z)=physicalLowerDiskLensRegion (F false z) := by
    rw [hG]
    exact actualLowerOblique_circle_eq _ hz.2.2
  have hRow := actualMellin_lensRow_eq_rawYUSRow hq τ hX
    (u:=u) (h:=h) (R:=R) (lam:=lam) c hRight hClear
    (physicalLowerDiskLensRegion (F false z)) ell z
  have hH := d8ActualStoppedH_inside E Q F q p a b u h R lam d ε ρ χ c ell false hzIn hzOther.le
  have hPhysical : (H z).ofLp =
      physicalMellinLensRow (endpointCircleLensRegion false (F false z)) q p a b u h R lam d ε χ c ell z ᵥ*
        (OuterReflection.lowerParametrixReflection
          (actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ) z)⁻¹ := by
    simpa only [Bool.false_eq_true,if_false,WithLp.ofLp_toLp] using
      congrArg (fun v : D8Row => v.ofLp) hH
  change Matrix.replicateRow (Fin 1) (H z).ofLp = Sl (F false z)*(Pl side (F false z))⁻¹
  rw [hPhysical,hLabel,hPl,hRow]
  ext i j
  simp only [Sl,hBack,G,f,φ,YL] <;> rfl

/-- A value assigned by H on an artificial seam is not needed to obtain
the common approach limit from either strict incident face. -/
theorem tendsto_nhdsWithin_of_eventually_eq_on_face
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {w : X} {H G : X→Y}
    (hG : ContinuousAt G w)
    (hEq : ∀ᶠ z in 𝓝 w, z∈S → H z=G z) :
    Tendsto H (𝓝[S] w) (𝓝 (G w)) := by
  have he : H =ᶠ[𝓝[S] w] G := by
    filter_upwards [hEq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hs
    exact hz hs
  exact hG.continuousWithinAt.tendsto.congr' he.symm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actualD7UpperCircleValue_eq_canonical_near_oblique
#print axioms Nuttall.DeficitI.d8ActualStoppedH_lowerOblique_eq_canonical_on_strict_sides
#print axioms Nuttall.DeficitI.tendsto_nhdsWithin_of_eventually_eq_on_face
