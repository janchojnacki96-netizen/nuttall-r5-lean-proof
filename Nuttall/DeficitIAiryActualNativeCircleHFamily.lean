import Nuttall.DeficitIMellinActualCircleSRegularAnglesOfRadius
import Nuttall.DeficitIMellinActualCircleOrdinaryHBankLp
import Nuttall.DeficitIMellinActualD8CircleY2Bound
import Nuttall.DeficitID10ActualMomentSourceContinuationOfRadius
import Nuttall.DeficitIAiryActualNativeCircleHNormal
import Nuttall.DeficitINativeCircleRegularAnglePullback
import Nuttall.DeficitIMellinActualCircleSRegularAngles
import Nuttall.DeficitIAiryActualD7RegularAngles
import Nuttall.DeficitIAiryActualUpperCutFinite
import Nuttall.DeficitIAiryActualCircleDelta
import Nuttall.DeficitIMellinActualOuterInverseContinuity

/-! On the actual Fin 24 circle cells, both physical normal
banks exist at almost every arclength point and obey their
actual jump. Node exceptions come from the real P/S analysis
and native circle geometry, not an assumed a.e. trace. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds Nuttall.DeficitI.RightStripGlobalGraphRegular
open Nuttall.DeficitI.OuterReflection Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate ENNReal

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2200000 in
/-- Internal assembly with fixed real physical parameters.  The
rank-domain theorem below supplies the two genuine angular
certificates; this local proof only transports them to E. -/
private theorem native_circle_regular_banks_of_angle_data
    {n k : ℕ} {a b u h R lam ε d ρ κ c₀ K W M MTube Xr δ Kmax L : ℝ}
    {χ : ℝ→ℝ} {chartUpper chartLower : ℂ→ℂ} (c : Fin k→ℂ) (ell : ℂ)
    (lower : Bool) (F : CauchyLensEndpointAssemblyData) (orientation : ℝ)
    (hFrameTip : F.chart.tip=d8CircleCenter a b (!lower))
    (hFrameAxis : F.o=d8CircleRadial (!lower)) (hFrameRadius : F.ρ=ρ)
    (hOri : orientation=1 ∨ orientation= -1)
    (hd : 0<d) (hρ : 0<ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ MTube 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (MTube*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (B : D7CircleBudget (n:ℝ) ρ κ ε c₀ K W M)
    (badP badS : Set ℝ) (hBP : badP.Finite) (hBS : badS.Finite) :
    let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
    let chart := if lower then chartLower else chartUpper
    let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) chartUpper φ
    let P := if lower then lowerParametrixReflection PU else PU
    let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion (!lower) (chart z))
      n k a b u h R lam d ε χ c ell z
    let Aphys := cartPoint a (if lower then -b else b)
    let N := fun z : ℂ => (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
    let H := fun z : ℂ => if ‖z-Aphys‖<ρ then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
    let bank (τ : ℝ) (z : ℂ) := if orientation*τ=1 then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
    (∀ θ∈Ico (0:ℝ) (2*Real.pi) \ badP,
      let v := γ θ
      let w := if lower then conj v else v
      v∉curvedCut b χ ∧ ContinuousAt PU w ∧
        ∃ T : D7CircleTrace (n:ℝ) ρ κ ε c₀ K W M,
          T.Nu=actualD7OuterUnit a b d χ (deriv χ) w ∧
          T.Nl=actualD7OuterUnit a b d χ (deriv χ) (conj w) ∧
          d7CircleUpper T=PU w ∧ T.Pl=lowerParametrixReflection PU (conj w)) →
    (∀ θ∈Ico (0:ℝ) (2*Real.pi) \ badS,
      γ θ∉range (physicalMomentPoint a b χ) ∧ ContinuousAt S (γ θ)) →
    ∀ i : Fin 24, ∀ᵐ s ∂volume.restrict (F.support (.inl i)),
      s∈Ioo 0 (F.cellLen i) ∧
      F.point (.inl i) s∉range (physicalMomentPoint a b χ) ∧
      (∀ τ : ℝ, τ=1 ∨ τ= -1 →
        Tendsto (fun r : ℝ => H
          (F.point (.inl i) s+(((orientation*τ)*r:ℝ):ℂ)*Complex.I*F.velocity (.inl i) s))
          (𝓝[>] (0:ℝ)) (𝓝 (bank τ (F.point (.inl i) s)))) ∧
      bank 1 (F.point (.inl i) s)=bank (-1) (F.point (.inl i) s) ᵥ*
        (actualD7CircleDelta (n:ℝ) ρ a b d χ chartUpper φ lower (decide (orientation=1))
          (F.point (.inl i) s)+1) := by
  classical
  intro φ γ chart PU P S Aphys N H bank hRegP hRegS
  let turn := Ico (0:ℝ) (2*Real.pi)
  let bad := badP ∪ badS
  have hBad : bad.Finite := hBP.union hBS
  intro i
  let θ (s : ℝ) := cauchyLensCircleCut F.α F.β i.val+s/ρ
  have hAE : ∀ᵐ s ∂volume.restrict (F.support (.inl i)),
      s∈Ioo 0 (F.cellLen i) ∧ θ s∈turn \ bad := by
    have HH := F.cell_parameter_regular_angles_ae i bad hBad
    dsimp only at HH
    rw [hFrameRadius] at HH
    exact HH
  filter_upwards [hAE] with s hs
  have hAngleP : θ s∈turn \ badP := ⟨hs.2.1,fun h => hs.2.2 (Or.inl h)⟩
  have hAngleS : θ s∈turn \ badS := ⟨hs.2.1,fun h => hs.2.2 (Or.inr h)⟩
  let v := γ (θ s)
  let w := if lower then conj v else v
  have hPt : F.point (.inl i) s=v := by
    have HH := F.cellPoint_eq_D8_circle_at_angular_parameter a b ρ s (!lower) i
      hFrameTip hFrameAxis hFrameRadius
    cases lower <;> exact HH
  have hPair : (if lower then conj w else w)=v := by cases lower <;> simp [w]
  have hSc : ContinuousAt S v := (hRegS (θ s) hAngleS).2
  have hL' := hRegP (θ s) hAngleP
  change v∉curvedCut b χ ∧ ContinuousAt PU w ∧
    (∃ T : D7CircleTrace (n:ℝ) ρ κ ε c₀ K W M,
      T.Nu=actualD7OuterUnit a b d χ (deriv χ) w ∧
      T.Nl=actualD7OuterUnit a b d χ (deriv χ) (conj w) ∧
      d7CircleUpper T=PU w ∧ T.Pl=lowerParametrixReflection PU (conj w)) at hL'
  obtain ⟨hOff,hPc,T,hNu,hNl,hPu,hPl⟩ := hL'
  have hPinv : ContinuousAt (fun z => (P z)⁻¹) v := by
    cases lower
    · change ContinuousAt (fun z => (PU z)⁻¹) w
      exact actualD7UpperCircleValue_inverse_continuousAt_of_D7 T B hPu hPc
    · change ContinuousAt (fun z => (lowerParametrixReflection PU z)⁻¹) v
      have hv : conj w=v := hPair
      rw [←hv]
      exact (actualD7LowerCircleValue_continuousAt_of_upper T B hPl hPc).2
  have hNInv (z : ℂ) :
      (N z)⁻¹=(↑(actualD7OuterUnit a b d χ (deriv χ) z)⁻¹ : Mat) := by
    apply Matrix.inv_eq_left_inv
    exact (actualD7OuterUnit a b d χ (deriv χ) z).inv_val
  have hNc : ContinuousAt (fun z => (N z)⁻¹) v := by
    have hEq : (fun z => (N z)⁻¹)=physicalMellinOuterModelInv a b d χ := by
      funext z
      exact (hNInv z).trans (actualD7OuterUnit_value a b d χ (deriv χ) z).2
    rw [hEq]
    exact (actual_mellin_outerModelInv_continuousAt_off_cut hd hρ.le HT HS hOff).1
  let inRow := S v ᵥ* (P v)⁻¹
  let outRow := S v ᵥ* (N v)⁻¹
  obtain ⟨hIn,hOut⟩ := physical_circle_H_radial_side_limits
    (S:=S) (P:=P) (N:=N) (A:=Aphys) (ρ:=ρ) hSc hPinv hNc
  have hCenter : F.chart.tip=Aphys := by
    rw [hFrameTip]
    cases lower <;> apply Complex.ext <;> simp [Aphys,d8CircleCenter,cauchyD8CircleCenter]
  refine ⟨hs.1,?_,?_,?_⟩
  · rw [hPt]
    exact (hRegS (θ s) hAngleS).1
  · intro τ hτ
    have hσ : orientation*τ=1 ∨ orientation*τ= -1 := by
      rcases hOri with ho|ho <;> rcases hτ with ht|ht <;> rw [ho,ht] <;> norm_num
    have hNorm := F.cell_H_normal_of_whole_side_limits i s orientation τ hσ
      (H:=H) (Hin:=inRow) (Hout:=outRow)
      (by rw [hCenter,hFrameRadius,hPt]; exact hIn)
      (by rw [hCenter,hFrameRadius,hPt]; exact hOut)
    rw [show bank τ (F.point (.inl i) s)=bank τ v from congrArg (bank τ) hPt]
    exact hNorm
  · have hΔ := actual_d7_circle_delta_eq_paired (w:=w) T lower (decide (orientation=1))
      hNu hNl hPu hPl
    rw [hPair] at hΔ
    have hNV : actualD7OuterUnit a b d χ (deriv χ) v=(if lower then T.Nl else T.Nu) := by
      cases lower
      · exact hNu.symm
      · have hv : conj w=v := hPair
        rw [←hv]
        exact hNl.symm
    have hPV : P v=(if lower then T.Pl else d7CircleUpper T) := by
      cases lower
      · exact hPu.symm
      · have hv : conj w=v := hPair
        change lowerParametrixReflection PU v=T.Pl
        rw [←hv]
        exact hPl.symm
    have hJ := d7CircleJump_common_row_orientations T B lower (S v)
    have hForward : outRow=inRow ᵥ* d7CircleJump T lower false := by
      simpa only [outRow,inRow,hNInv,hNV,hPV] using hJ.1
    have hReverse : inRow=outRow ᵥ* d7CircleJump T lower true := by
      simpa only [outRow,inRow,hNInv,hNV,hPV] using hJ.2
    rw [hPt,hΔ,sub_add_cancel]
    have hNeg : (-1:ℝ)≠1 := by norm_num
    rcases hOri with hOri|hOri
    · have hp : bank 1 v=inRow := by norm_num [bank,hOri,inRow]
      have hm : bank (-1) v=outRow := by norm_num [bank,hOri,outRow]
      have hDec : decide (orientation=1)=true := by simp [hOri]
      rw [hp,hm,hDec]
      exact hReverse
    · have hp : bank 1 v=outRow := by norm_num [bank,hOri,outRow]
      have hm : bank (-1) v=inRow := by norm_num [bank,hOri,inRow]
      have hDec : decide (orientation=1)=false := by simp [hOri,hNeg]
      rw [hp,hm,hDec]
      exact hForward

set_option maxHeartbeats 2500000 in
/-- One contact radius works for both actual native circle
families. At each cell's regular arclength points the true E
normal and its signed jump are those of the same physical H,
on both directed banks. No conclusion at an excluded node. -/
theorem exists_actual_d7_native_circle_family_normal_ae (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ {n k : ℕ} (hn : 0<n) (hn₁ : 1<n)
      (t : ℝ) (hx : 0<Real.pi*Real.exp (4*t))
      (p : PhaseParameterVector) (hp : p∈saddleParamDomain C E)
      (Xr : ℝ) (hX : RightAnchor C E Xr)
      {χ : ℝ→ℝ}
      (hχ : χ=closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr)
      (c : Fin k→ℂ) (ell : ℂ)
      {δ L M dlo dhi : ℝ} {chartUpper chartLower LcU LcL F₁U F₂U F₁L F₂L : ℂ→ℂ}
      (Q : Scales) (lower : Bool) (F : CauchyLensEndpointAssemblyData) (orientation : ℝ),
      let a := p 0
      let b := p 1
      let u := p 2
      let h := p 3
      let R := p 4
      let lam := p 5
      let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hx)⁻¹
      let d := 4*(n:ℝ)*ε
      let ρ := 1/(Real.log (n:ℝ))^2
      let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
      let A := exteriorPhaseRayPoint a b 1 0
      let G := physicalSzegoValueCap δ Kmax
      let K := 2*Real.exp (szegoInfinityExponentCap G L)*
        Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*endpointRMax C))
      let κ := exteriorRayDecayCoeff (endpointUMin C) (2*endpointRMax C)
        (endpointBMin C E) (endpointRMax C)/(Q.U*Q.V)^(3/2:ℝ)
      let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
      let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
      let chart := if lower then chartLower else chartUpper
      let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) chartUpper φ
      let P := if lower then lowerParametrixReflection PU else PU
      let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion (!lower) (chart z))
        n k a b u h R lam d ε χ c ell z
      let Aphys := cartPoint a (if lower then -b else b)
      let N := fun z : ℂ => (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
      let H := fun z : ℂ => if ‖z-Aphys‖<ρ then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
      let bank (τ : ℝ) (z : ℂ) := if orientation*τ=1 then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
      F.chart.tip=d8CircleCenter a b (!lower) → F.o=d8CircleRadial (!lower) → F.ρ=ρ →
      (orientation=1 ∨ orientation= -1) → p 6=ε → ρ≤η → ρ<b → 2*ρ≤Q.R → Q.U*(2*ρ)≤Q.S → 2*ρ≤1 →
      Q.U=(10/9:ℝ)*dhi → 0<dhi → 2*dhi≤Q.C₁ → Q.C₁*ρ≤Q.S →
      Q.K*(2*ρ)≤Q.V⁻¹/8 → 0≤L → 1<M →
      PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
        (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
        (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
      D7CircleBudget (n:ℝ) ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G) →
      ∀ (DU : PhysicalEndpointInverseCertificate A LcU Q.R Q.S dlo dhi Q.K)
        (_DCU : Chart Q A chartUpper F₁U F₂U DU.Z DU.Z₁ 1)
        (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) LcL Q.R Q.S dlo dhi Q.K)
        (_DCL : Chart Q (cartPoint a (-b)) chartLower F₁L F₂L DL.Z DL.Z₁ (-1)),
        (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ (DU.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
        (∀ r∈Icc 0 Q.S, DU.Z (-(r:ℂ))∈curvedCut b χ) →
        (∀ r∈Icc 0 Q.S, DL.Z (-(r:ℂ))∈curvedCut b χ) →
        ∀ i : Fin 24, ∀ᵐ s ∂volume.restrict (F.support (.inl i)),
          s∈Ioo 0 (F.cellLen i) ∧
          F.point (.inl i) s∉range (physicalMomentPoint a b χ) ∧
          (∀ τ : ℝ, τ=1 ∨ τ= -1 →
            Tendsto (fun r : ℝ => H
              (F.point (.inl i) s+(((orientation*τ)*r:ℝ):ℂ)*Complex.I*F.velocity (.inl i) s))
              (𝓝[>] (0:ℝ)) (𝓝 (bank τ (F.point (.inl i) s)))) ∧
          bank 1 (F.point (.inl i) s)=bank (-1) (F.point (.inl i) s) ᵥ*
            (actualD7CircleDelta (n:ℝ) ρ a b d χ chartUpper φ lower (decide (orientation=1))
              (F.point (.inl i) s)+1) := by
  classical
  obtain ⟨ηC,hηC,hC⟩ := exists_actual_d7_upper_cut_finite C E hE
  obtain ⟨ηS,hηS,hSrc⟩ := exists_actual_original_source_circle_finite_angles C E hE
  refine ⟨min ηC ηS,lt_min hηC hηS,?_⟩
  intro n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M dlo dhi chartUpper chartLower
    LcU LcL F₁U F₂U F₁L F₂L Q lower F orientation a b u h R lam ε d ρ Kmax A G K κ φ γ chart PU P S
    Aphys N H bank hFrameTip hFrameAxis hFrameRadius hOri hPε hρη hρb hρR hρS hρ₁ hU hdhi hC₁ hCutρ hSmall hL hM HT HS B
    DU DCU DL DCL hBranch hAxisU hAxisL
  let turn := Ico (0:ℝ) (2*Real.pi)
  let source := range (physicalMomentPoint a b χ)
  have hnR : (1:ℝ)<n := by exact_mod_cast hn₁
  have hρ : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos (Real.log_pos hnR))
  have hR' : ρ<Q.R := by linarith only [hρ,hρR]
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hn hx).1
  have hd : 0<d := mul_pos (mul_pos (by norm_num) (zero_lt_one.trans hnR)) hε
  have hda : 128≤d*a := by
    have H := HT.guarded_disk_margin
    nlinarith only [H,mul_nonneg hd.le hρ.le]
  obtain ⟨PD,haMax,_,_⟩ := saddleParamDomain_inputs hE hp
  have hPD : PhaseData a b u h R lam ε := by rw [←hPε]; exact PD
  have hCircleEq :
      cauchyCirclePoint (d8CircleCenter a b (!lower)) (d8CircleRadial (!lower)) ρ=γ := by
    funext θ
    cases lower <;> rfl
  have hSource : (turn ∩ γ ⁻¹' source).Finite := by
    rw [←hCircleEq]
    have H := hSrc p Xr hp hX (!lower) ρ hρ (hρη.trans (min_le_right _ _))
    change (turn ∩ (cauchyCirclePoint (d8CircleCenter a b (!lower)) (d8CircleRadial (!lower)) ρ) ⁻¹'
      range (physicalMomentPoint a b χ)).Finite
    rw [hχ]
    exact H
  have hCut := hC p Xr χ hp hX hχ ρ hρ (hρη.trans (min_le_left _ _))
  have hCenter : A=cartPoint a b := by simp [A,exteriorPhaseRayPoint,cartPoint,mul_comm]
  let φp := fun z : ℂ => phaseWithRoot a u h R lam (p 6) z (curvedRoot a b χ z)
  have hBranchp : ∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      φp (DU.Z l)= -(4/3:ℂ)*l^(3/2:ℂ) := by
    intro l hl
    simpa only [φp,hPε] using hBranch l hl
  have hεp : 0<p 6 := hPε.symm ▸ hε
  obtain ⟨badP,hBP,hRegP⟩ := actual_d7_circle_regular_angles Q n hn hE hX hp hχ hd hda
    DU DCU HT HS hL hρ hρb.le hρR hρS hU hρ₁ hεp hM hdhi hC₁ hCutρ hSmall hCut lower
    hBranchp hAxisU
  have hChooseS {σ : ℝ} {Lc F F₁ F₂ : ℂ→ℂ} {A' : ℂ}
      (tip : Bool) (hσ : σ=(if tip then 1 else -1)) (hA' : A'=cartPoint a (σ*b))
      (DT : PhysicalEndpointInverseCertificate A' Lc Q.R Q.S dlo dhi Q.K)
      (DCT : Chart Q A' F F₁ F₂ DT.Z DT.Z₁ σ)
      (hAxis : ∀ r∈Icc 0 Q.S, DT.Z (-(r:ℂ))∈curvedCut b χ)
      (hΓ : cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ=γ)
      (hSdef : (fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F z))
        n k a b u h R lam d ε χ c ell z)=S) :
      ∃ badS : Set ℝ, badS.Finite ∧ ∀ θ∈turn \ badS, γ θ∉source ∧ ContinuousAt S (γ θ) := by
    subst A'
    have hSrc' :
        (turn ∩ (cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ) ⁻¹' source).Finite := by
      rw [hΓ]
      exact hSource
    obtain ⟨bs,hbs,hLocal⟩ := actual_mellin_circle_S_finite_regular_angles
      hn hn₁ t hx c ell tip hσ Q DT DCT hU hdhi hC₁ hAxis hPD HT HS hρb hR' hCutρ hSrc'
    refine ⟨bs,hbs,fun θ hθ => ?_⟩
    have H := hLocal θ hθ
    change cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ θ∉source ∧
      ContinuousAt (fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F z))
        n k a b u h R lam d ε χ c ell z)
        (cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ θ) at H
    have hAt : cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ θ=γ θ :=
      congrFun hΓ θ
    rw [hAt,hSdef] at H
    exact H
  have hST : ∃ badS : Set ℝ, badS.Finite ∧
      ∀ θ∈turn \ badS, γ θ∉source ∧ ContinuousAt S (γ θ) := by
    cases lower
    · have hA' : A=cartPoint a ((1:ℝ)*b) := by simpa only [one_mul] using hCenter
      exact hChooseS true rfl hA' DU DCU hAxisU hCircleEq rfl
    · have hA' : cartPoint a (-b)=cartPoint a ((-1:ℝ)*b) := by rw [neg_one_mul]
      exact hChooseS false rfl hA' DL DCL hAxisL hCircleEq rfl
  obtain ⟨badS,hBS,hRegS⟩ := hST
  refine native_circle_regular_banks_of_angle_data
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
    (κ:=κ) (c₀:=Q.V⁻¹) (K:=K) (W:=Real.exp (G/2)) (M:=Real.exp G) (MTube:=M)
    (chartUpper:=chartUpper) (chartLower:=chartLower) c ell lower F orientation
    hFrameTip hFrameAxis hFrameRadius hOri hd hρ HT HS B badP badS hBP hBS ?_ hRegS
  intro θ hθ
  have HH := hRegP θ hθ
  rw [hPε] at HH
  exact HH


/- Compute the actual finite P and S angle exclusions once. The checked
normal-bank transport and compact physical Y₂ estimate then give both
native ordinary trace and scaled angular L² for those same rows. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem exists_actual_d7_native_circle_family_and_ordinary_memLp_of_radius (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ {n k : ℕ} (hn : 0<n) (hn₁ : 1<n)
      (t : ℝ) (hx : 0<Real.pi*Real.exp (4*t))
      (p : PhaseParameterVector) (hp : p∈saddleParamDomain C E)
      (Xr : ℝ) (hX : RightAnchor C E Xr)
      {χ : ℝ→ℝ}
      (hχ : χ=closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr)
      (c : Fin k→ℂ) (ell : ℂ)
      {δ L M ρ dlo dhi : ℝ} {chartUpper chartLower LcU LcL F₁U F₂U F₁L F₂L : ℂ→ℂ}
      (Q : Scales) (lower : Bool) (F : CauchyLensEndpointAssemblyData) (orientation : ℝ),
      let a := p 0
      let b := p 1
      let u := p 2
      let h := p 3
      let R := p 4
      let lam := p 5
      let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hx)⁻¹
      let d := 4*(n:ℝ)*ε
      let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
      let A := exteriorPhaseRayPoint a b 1 0
      let G := physicalSzegoValueCap δ Kmax
      let K := 2*Real.exp (szegoInfinityExponentCap G L)*
        Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*endpointRMax C))
      let κ := exteriorRayDecayCoeff (endpointUMin C) (2*endpointRMax C)
        (endpointBMin C E) (endpointRMax C)/(Q.U*Q.V)^(3/2:ℝ)
      let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
      let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
      let chart := if lower then chartLower else chartUpper
      let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) chartUpper φ
      let P := if lower then lowerParametrixReflection PU else PU
      let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion (!lower) (chart z))
        n k a b u h R lam d ε χ c ell z
      let Aphys := cartPoint a (if lower then -b else b)
      let N := fun z : ℂ => (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
      let H := fun z : ℂ => if ‖z-Aphys‖<ρ then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
      let bank (τ : ℝ) (z : ℂ) := if orientation*τ=1 then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
      let μ : Measure ℝ := ENNReal.ofReal ρ • volume.restrict (Ico (0:ℝ) (2*Real.pi))
      F.chart.tip=d8CircleCenter a b (!lower) → F.o=d8CircleRadial (!lower) → F.ρ=ρ →
      (orientation=1 ∨ orientation= -1) → p 6=ε → 0<ρ → ρ≤η → ρ<b → 2*ρ≤Q.R → Q.U*(2*ρ)≤Q.S → 2*ρ≤1 →
      Q.U=(10/9:ℝ)*dhi → 0<dhi → 2*dhi≤Q.C₁ → Q.C₁*ρ≤Q.S →
      Q.K*(2*ρ)≤Q.V⁻¹/8 → 0≤L → 1<M →
      PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
        (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
        (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
      D7CircleBudget (n:ℝ) ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G) →
      ∀ (DU : PhysicalEndpointInverseCertificate A LcU Q.R Q.S dlo dhi Q.K)
        (_DCU : Chart Q A chartUpper F₁U F₂U DU.Z DU.Z₁ 1)
        (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) LcL Q.R Q.S dlo dhi Q.K)
        (_DCL : Chart Q (cartPoint a (-b)) chartLower F₁L F₂L DL.Z DL.Z₁ (-1)),
        (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ (DU.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
        (∀ r∈Icc 0 Q.S, DU.Z (-(r:ℂ))∈curvedCut b χ) →
        (∀ r∈Icc 0 Q.S, DL.Z (-(r:ℂ))∈curvedCut b χ) →
        (∀ i : Fin 24, ∀ᵐ s ∂volume.restrict (F.support (.inl i)),
          s∈Ioo 0 (F.cellLen i) ∧
          F.point (.inl i) s∉range (physicalMomentPoint a b χ) ∧
          (∀ τ : ℝ, τ=1 ∨ τ= -1 →
            Tendsto (fun r : ℝ => H
              (F.point (.inl i) s+(((orientation*τ)*r:ℝ):ℂ)*Complex.I*F.velocity (.inl i) s))
              (𝓝[>] (0:ℝ)) (𝓝 (bank τ (F.point (.inl i) s)))) ∧
          bank 1 (F.point (.inl i) s)=bank (-1) (F.point (.inl i) s) ᵥ*
            (actualD7CircleDelta (n:ℝ) ρ a b d χ chartUpper φ lower (decide (orientation=1))
              (F.point (.inl i) s)+1)) ∧
        MemLp (fun θ : ℝ => S (γ θ) ᵥ* (P (γ θ))⁻¹) 2 μ ∧
        MemLp (fun θ : ℝ => S (γ θ) ᵥ* physicalMellinOuterModelInv a b d χ (γ θ)) 2 μ := by
  classical
  obtain ⟨ηC,hηC,hC⟩ := exists_actual_d7_upper_cut_finite C E hE
  obtain ⟨ηS,hηS,hSrc⟩ := exists_actual_original_source_circle_finite_angles C E hE
  refine ⟨min ηC ηS,lt_min hηC hηS,?_⟩
  intro n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M ρ dlo dhi chartUpper chartLower
    LcU LcL F₁U F₂U F₁L F₂L Q lower F orientation a b u h R lam ε d Kmax A G K κ φ γ chart PU P S
    Aphys N H bank μ hFrameTip hFrameAxis hFrameRadius hOri hPε hρ hρη hρb hρR hρS hρ₁ hU hdhi hC₁ hCutρ hSmall hL hM HT HS B
    DU DCU DL DCL hBranch hAxisU hAxisL
  let turn := Ico (0:ℝ) (2*Real.pi)
  let source := range (physicalMomentPoint a b χ)
  have hnR : (1:ℝ)<n := by exact_mod_cast hn₁
  have hR' : ρ<Q.R := by linarith only [hρ,hρR]
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hn hx).1
  have hd : 0<d := mul_pos (mul_pos (by norm_num) (zero_lt_one.trans hnR)) hε
  have hda : 128≤d*a := by
    have H := HT.guarded_disk_margin
    nlinarith only [H,mul_nonneg hd.le hρ.le]
  obtain ⟨PD,haMax,_,_⟩ := saddleParamDomain_inputs hE hp
  have hPD : PhaseData a b u h R lam ε := by rw [←hPε]; exact PD
  have hu : 0<u := PD.u_pos
  have haX : a<Xr := by linarith only [haMax,hX.1,endpointRMax_pos C]
  have hAna (y : ℝ) (hy : y∈Ioo (-b) b) : AnalyticAt ℝ χ y := by
    rw [hχ]
    exact closedZeroCoordinate_analyticAt PD haX (hX.2 p hp) hy
  have hCont : ContinuousOn χ (Icc (-b) b) := HS.graph.graph_cont
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  have hEven (y : ℝ) (hy : y∈Ioo (-b) b) : χ (-y)=χ y := by
    rw [hχ]
    exact closedZeroCoordinate_even_height hE hX hp y (Ioo_subset_Icc_self hy)
  have hRight (y : ℝ) (hy : y∈Ioo (-b) b) : a≤χ y :=
    (HS.graph.graph_value y hy).1.le
  have hSecond (y : ℝ) (hy : y∈Ioo (-b) b) :
      HasDerivAt (deriv χ) (deriv (deriv χ) y) y :=
    (hAna y hy).deriv.differentiableAt.hasDerivAt
  have hDen : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight n d ε)) := by
    have H := physicalMellin_weightedSource_integrable_of_tube_of_radius hn t hx c hρ.le HT HS 0
    simpa only [pow_zero,one_mul] using H
  obtain ⟨B₂,hB₂⟩ := actual_mellinY₂_bounded_on_D8_circle_off_source_of_local_continuity hn c t hx lower
    hρ hρb hM hCont hEnds hEven hRight HS.graph.graph_deriv HS.graph.graph_deriv_cont
    hSecond HT rfl hda hDen
  have hCircleEq :
      cauchyCirclePoint (d8CircleCenter a b (!lower)) (d8CircleRadial (!lower)) ρ=γ := by
    funext θ
    cases lower <;> rfl
  have hSource : (turn ∩ γ ⁻¹' source).Finite := by
    rw [←hCircleEq]
    have H := hSrc p Xr hp hX (!lower) ρ hρ (hρη.trans (min_le_right _ _))
    change (turn ∩ (cauchyCirclePoint (d8CircleCenter a b (!lower)) (d8CircleRadial (!lower)) ρ) ⁻¹'
      range (physicalMomentPoint a b χ)).Finite
    rw [hχ]
    exact H
  have hCut := hC p Xr χ hp hX hχ ρ hρ (hρη.trans (min_le_left _ _))
  have hCenter : A=cartPoint a b := by simp [A,exteriorPhaseRayPoint,cartPoint,mul_comm]
  let φp := fun z : ℂ => phaseWithRoot a u h R lam (p 6) z (curvedRoot a b χ z)
  have hBranchp : ∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      φp (DU.Z l)= -(4/3:ℂ)*l^(3/2:ℂ) := by
    intro l hl
    simpa only [φp,hPε] using hBranch l hl
  have hεp : 0<p 6 := hPε.symm ▸ hε
  obtain ⟨badP,hBP,hRegP⟩ := actual_d7_circle_regular_angles Q n hn hE hX hp hχ hd hda
    DU DCU HT HS hL hρ hρb.le hρR hρS hU hρ₁ hεp hM hdhi hC₁ hCutρ hSmall hCut lower
    hBranchp hAxisU
  have hChooseS {σ : ℝ} {Lc F F₁ F₂ : ℂ→ℂ} {A' : ℂ}
      (tip : Bool) (hσ : σ=(if tip then 1 else -1)) (hA' : A'=cartPoint a (σ*b))
      (DT : PhysicalEndpointInverseCertificate A' Lc Q.R Q.S dlo dhi Q.K)
      (DCT : Chart Q A' F F₁ F₂ DT.Z DT.Z₁ σ)
      (hAxis : ∀ r∈Icc 0 Q.S, DT.Z (-(r:ℂ))∈curvedCut b χ)
      (hΓ : cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ=γ)
      (hSdef : (fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F z))
        n k a b u h R lam d ε χ c ell z)=S) :
      ∃ badS : Set ℝ, badS.Finite ∧ ∀ θ∈turn \ badS, γ θ∉source ∧ ContinuousAt S (γ θ) := by
    subst A'
    have hSrc' :
        (turn ∩ (cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ) ⁻¹' source).Finite := by
      rw [hΓ]
      exact hSource
    obtain ⟨bs,hbs,hLocal⟩ := actual_mellin_circle_S_finite_regular_angles_of_radius
      hn hn₁ t hx c ell tip hσ Q DT DCT hU hdhi hC₁ hAxis hρ hPD HT HS hρb hR' hCutρ hSrc'
    refine ⟨bs,hbs,fun θ hθ => ?_⟩
    have H := hLocal θ hθ
    change cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ θ∉source ∧
      ContinuousAt (fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F z))
        n k a b u h R lam d ε χ c ell z)
        (cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ θ) at H
    have hAt : cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ θ=γ θ :=
      congrFun hΓ θ
    rw [hAt,hSdef] at H
    exact H
  have hST : ∃ badS : Set ℝ, badS.Finite ∧
      ∀ θ∈turn \ badS, γ θ∉source ∧ ContinuousAt S (γ θ) := by
    cases lower
    · have hA' : A=cartPoint a ((1:ℝ)*b) := by simpa only [one_mul] using hCenter
      exact hChooseS true rfl hA' DU DCU hAxisU hCircleEq rfl
    · have hA' : cartPoint a (-b)=cartPoint a ((-1:ℝ)*b) := by rw [neg_one_mul]
      exact hChooseS false rfl hA' DL DCL hAxisL hCircleEq rfl
  obtain ⟨badS,hBS,hRegS⟩ := hST
  refine ⟨?_,?_⟩
  · refine native_circle_regular_banks_of_angle_data
      (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      (κ:=κ) (c₀:=Q.V⁻¹) (K:=K) (W:=Real.exp (G/2)) (M:=Real.exp G) (MTube:=M)
      (chartUpper:=chartUpper) (chartLower:=chartLower) c ell lower F orientation
      hFrameTip hFrameAxis hFrameRadius hOri hd hρ HT HS B badP badS hBP hBS ?_ hRegS
    intro θ hθ
    have HH := hRegP θ hθ
    rw [hPε] at HH
    exact HH
  · have hPoint (θ : ℝ) (hθ : θ∈turn \ (badP ∪ badS)) :
        θ∈turn \ badP ∧ θ∈turn \ badS :=
      ⟨⟨hθ.1,fun hb => hθ.2 (Or.inl hb)⟩,⟨hθ.1,fun hb => hθ.2 (Or.inr hb)⟩⟩
    refine actual_mellin_circle_ordinary_H_bank_memLp (B₂:=B₂)
      hn t hx (chartUpper:=chartUpper) (chartLower:=chartLower) c ell hRight hu hρ hρb hM
        lower (badP ∪ badS) (hBP.union hBS) hda HT HS B ?_ ?_
    · intro θ hθ v w
      have HSθ := (hRegS θ (hPoint θ hθ).2).2
      have H := hRegP θ (hPoint θ hθ).1
      rw [hPε] at H
      obtain ⟨hOff,hPU,T,hNu,hNl,hUp,hLow⟩ := H
      exact ⟨hOff,HSθ,hPU,T,hNu,hNl,hUp,hLow⟩
    · intro θ hθ
      exact hB₂ θ (hRegS θ (hPoint θ hθ).2).1

/- The two physical tips at the supplied radius, with the same directed
normal and the same arclength-scaled angle measure as the stock W input. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem exists_actual_d10_circle_boundary_fields_of_same_physical_data_of_radius (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ {n k : ℕ} (hn : 0<n) (hn₁ : 1<n)
      (t : ℝ) (hx : 0<Real.pi*Real.exp (4*t))
      (p : PhaseParameterVector) (hp : p∈saddleParamDomain C E)
      (Xr : ℝ) (hX : RightAnchor C E Xr)
      {χ : ℝ→ℝ}
      (hχ : χ=closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr)
      (c : Fin k→ℂ) (ell : ℂ)
      {δ L M ρ dlo dhi : ℝ} {chartUpper chartLower LcU LcL F₁U F₂U F₁L F₂L : ℂ→ℂ}
      (Q : Scales) (frames : Bool → CauchyLensEndpointAssemblyData) (circle : Bool → ℝ),
      let a := p 0
      let b := p 1
      let u := p 2
      let h := p 3
      let R := p 4
      let lam := p 5
      let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hx)⁻¹
      let d := 4*(n:ℝ)*ε
      let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
      let A := exteriorPhaseRayPoint a b 1 0
      let G := physicalSzegoValueCap δ Kmax
      let K := 2*Real.exp (szegoInfinityExponentCap G L)*
        Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*endpointRMax C))
      let κ := exteriorRayDecayCoeff (endpointUMin C) (2*endpointRMax C)
        (endpointBMin C E) (endpointRMax C)/(Q.U*Q.V)^(3/2:ℝ)
      let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
      let γ := fun (tip : Bool) (θ : ℝ) =>
        if tip then cauchyD8UpperCircle a b ρ θ else cauchyD8LowerCircle a b ρ θ
      let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) chartUpper φ
      let P := fun tip : Bool => if tip then PU else lowerParametrixReflection PU
      let chart := fun tip : Bool => if tip then chartUpper else chartLower
      let S := fun (tip : Bool) (z : ℂ) => physicalMellinLensRow (endpointCircleLensRegion tip (chart tip z))
        n k a b u h R lam d ε χ c ell z
      let N := fun z : ℂ => (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
      let HC := fun (tip : Bool) (z : ℂ) =>
        if ‖z-(frames tip).chart.tip‖<ρ then S tip z ᵥ* (P tip z)⁻¹ else S tip z ᵥ* (N z)⁻¹
      let bank := fun (tip : Bool) (τ : ℝ) (z : ℂ) =>
        if circle tip*τ=1 then S tip z ᵥ* (P tip z)⁻¹ else S tip z ᵥ* (N z)⁻¹
      let μ : Measure ℝ := ENNReal.ofReal ρ • volume.restrict (Ico (0:ℝ) (2*Real.pi))
      (∀ tip, (frames tip).chart.tip=d8CircleCenter a b tip) →
      (∀ tip, (frames tip).o=d8CircleRadial tip) → (∀ tip, (frames tip).ρ=ρ) →
      (∀ tip, circle tip=1 ∨ circle tip= -1) → p 6=ε → 0<ρ → ρ≤η → ρ<b → 2*ρ≤Q.R → Q.U*(2*ρ)≤Q.S → 2*ρ≤1 →
      Q.U=(10/9:ℝ)*dhi → 0<dhi → 2*dhi≤Q.C₁ → Q.C₁*ρ≤Q.S →
      Q.K*(2*ρ)≤Q.V⁻¹/8 → 0≤L → 1<M →
      PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
        (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
        (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
      D7CircleBudget (n:ℝ) ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G) →
      ∀ (DU : PhysicalEndpointInverseCertificate A LcU Q.R Q.S dlo dhi Q.K)
        (_DCU : Chart Q A chartUpper F₁U F₂U DU.Z DU.Z₁ 1)
        (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) LcL Q.R Q.S dlo dhi Q.K)
        (_DCL : Chart Q (cartPoint a (-b)) chartLower F₁L F₂L DL.Z DL.Z₁ (-1)),
        (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ (DU.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
        (∀ r∈Icc 0 Q.S, DU.Z (-(r:ℂ))∈curvedCut b χ) →
        (∀ r∈Icc 0 Q.S, DL.Z (-(r:ℂ))∈curvedCut b χ) →
        (∀ tip (i : Fin 24), ∀ᵐ s ∂volume.restrict ((frames tip).support (.inl i)),
          (∀ τ : ℝ, τ=1 ∨ τ= -1 →
            Tendsto (fun r : ℝ => HC tip ((frames tip).point (.inl i) s+
              ((((circle tip*τ)*r:ℝ):ℂ)*Complex.I)*(frames tip).velocity (.inl i) s))
              (𝓝[>] (0:ℝ)) (𝓝 (bank tip τ ((frames tip).point (.inl i) s)))) ∧
          bank tip 1 ((frames tip).point (.inl i) s)=bank tip (-1) ((frames tip).point (.inl i) s) ᵥ*
            (actualD7CircleDelta (n:ℝ) ρ a b d χ chartUpper φ (!tip) (decide (circle tip=1))
              ((frames tip).point (.inl i) s)+1)) ∧
        (∀ tip, MemLp (fun θ : ℝ => S tip (γ tip θ) ᵥ* (P tip (γ tip θ))⁻¹) 2 μ ∧
          MemLp (fun θ : ℝ => S tip (γ tip θ) ᵥ* physicalMellinOuterModelInv a b d χ (γ tip θ)) 2 μ) := by
  classical
  obtain ⟨η,hη,HBoth⟩ := exists_actual_d7_native_circle_family_and_ordinary_memLp_of_radius C E hE
  refine ⟨η,hη,?_⟩
  intro n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M ρ dlo dhi chartUpper chartLower
    LcU LcL F₁U F₂U F₁L F₂L Q frames circle a b u h R lam ε d Kmax A G K κ φ
    γ PU P chart S N HC bank μ hTip hOut hRadius hOri hPε hρ hCap hρb hρR hρS hρ₁ hU hdhi hC₁ hCut hSmall
    hL hM HT HS B DU DCU DL DCL hBranch hAxisU hAxisL
  have hCenter (tip : Bool) : (frames tip).chart.tip=cartPoint a (if tip then b else -b) := by
    rw [hTip tip]
    cases tip <;> apply Complex.ext <;>
      simp [d8CircleCenter,cauchyD8CircleCenter,cartPoint,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im]
  have hLower := @HBoth n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M ρ dlo dhi chartUpper chartLower
    LcU LcL F₁U F₂U F₁L F₂L Q true (frames false) (circle false)
    (hTip false) (hOut false) (hRadius false) (hOri false) hPε hρ hCap
    hρb hρR hρS hρ₁ hU hdhi hC₁ hCut hSmall hL hM HT HS B DU DCU DL DCL hBranch hAxisU hAxisL
  have hUpper := @HBoth n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M ρ dlo dhi chartUpper chartLower
    LcU LcL F₁U F₂U F₁L F₂L Q false (frames true) (circle true)
    (hTip true) (hOut true) (hRadius true) (hOri true) hPε hρ hCap
    hρb hρR hρS hρ₁ hU hdhi hC₁ hCut hSmall hL hM HT HS B DU DCU DL DCL hBranch hAxisU hAxisL
  refine ⟨?_,?_⟩
  · intro tip i
    cases tip
    · filter_upwards [hLower.1 i] with s hs
      simpa only [HC,bank,P,S,chart,PU,N,hCenter,Bool.false_eq_true,if_false,if_true,Bool.not_false, Bool.not_true]
        using hs.2.2
    · filter_upwards [hUpper.1 i] with s hs
      simpa only [HC,bank,P,S,chart,PU,N,hCenter,Bool.false_eq_true,if_false,if_true,Bool.not_false, Bool.not_true]
        using hs.2.2
  · intro tip
    cases tip
    · simpa only [S,P,γ,μ,chart,PU,φ,a,b,u,h,R,lam,d,ε,Bool.false_eq_true,if_false,if_true,Bool.not_true] using hLower.2
    · simpa only [S,P,γ,μ,chart,PU,φ,a,b,u,h,R,lam,d,ε,Bool.false_eq_true,if_false,if_true,Bool.not_false] using hUpper.2

end

#print axioms Nuttall.DeficitI.exists_actual_d7_native_circle_family_normal_ae
#print axioms Nuttall.DeficitI.exists_actual_d7_native_circle_family_and_ordinary_memLp_of_radius
#print axioms Nuttall.DeficitI.exists_actual_d10_circle_boundary_fields_of_same_physical_data_of_radius

end Nuttall.DeficitI
