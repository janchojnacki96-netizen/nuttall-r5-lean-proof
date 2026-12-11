import Nuttall.DeficitIAiryActualCircleValueFields
import Nuttall.DeficitIAiryActualCircleSectorTable
import Nuttall.DeficitIAiryActualTrueWedgePhaseCap
import Nuttall.DeficitIAiryD7Certificate
import Nuttall.DeficitIOuterReflection

/-! Actual paired-circle value trace for D7. This chooses no second
Mellin data, no normal limit, and no substitute outgoing ray. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped ComplexConjugate Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

/-- Actual upper value, with the manuscript table and literal
same-model-radius shift. The lower value is the existing
`lowerParametrixReflection` of this function, not reflection
of any unknown coefficient or of the row S. -/
def actualD7UpperCircleValue
    (q ρ a b d : ℝ) (χ χ' : ℝ→ℝ) (chart φ : ℂ→ℂ) (w : ℂ) : Mat := by
  classical
  let l := chart w
  let θ := l.arg
  let ζ := ((q^(2/3:ℝ):ℝ):ℂ)*l
  let sector := d7CircleTableSector θ
  let N := actualD7OuterUnit a b d χ χ' w
  let F := actualD7HalfWeightUnit d w
  let f := Complex.exp (weightLog d w)
  let inside := decide (physicalSameRadiusExitWedge chart (cartPoint a b) Complex.I 1 (2*ρ) w)
  exact d7ShiftExit inside (d7PhysicalParametrix N F sector ζ θ)
    (d7ExitCoefficient f (φ w) q)

/-- Assemble the verified signed real cap and the literal sector
for the very same physical data. The phase-disk branch and the
negative-axis membership are the existing same-chart exports.
There is no assumed matching, H row jump, or joint norm. -/
theorem actual_d7_paired_circle_trace
    {C E Xr d ρ δ Kmax Lcap M dlo dhi : ℝ}
    {p : PhaseParameterVector} {χ : ℝ→ℝ} {chart Lc F₁ F₂ : ℂ→ℂ} {w : ℂ}
    (Q : Scales) (n : ℕ) (hn : 0<n)
    (hE : 0≤E) (hX : Nuttall.DeficitI.RightStripGlobalGraph.RightAnchor C E Xr) (hp : p∈saddleParamDomain C E)
    (hχ : χ=closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr)
    (hd : 0<d) (hda : 128≤d*(p 0))
    (D : PhysicalEndpointInverseCertificate (exteriorPhaseRayPoint (p 0) (p 1) 1 0)
      Lc Q.R Q.S dlo dhi Q.K)
    (DC : Chart Q (exteriorPhaseRayPoint (p 0) (p 1) 1 0) chart F₁ F₂ D.Z D.Z₁ 1)
    (HT : PhysicalCutTubeClearance (p 0) δ Kmax d ρ M 128 (curvedCut (p 1) χ))
    (HS : SzegoLocalTubeData (p 0) (p 1) Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut (p 1) χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard (p 0)))
    (hL : 0≤Lcap) (hρ : 0<ρ) (hρb : ρ≤p 1) (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (hU : Q.U=(10/9:ℝ)*dhi) (hρ₁ : 2*ρ≤1) (hε : 0<p 6)
    (hM : 1<M) (hw : ‖w-cartPoint (p 0) (p 1)‖=ρ)
    (hOff : w∉curvedCut (p 1) χ) (hSlit : chart w∈Complex.slitPlane) :
    let a := p 0
    let b := p 1
    let ε := p 6
    let q := (n:ℝ)
    let G := physicalSzegoValueCap δ Kmax
    let K := 2*Real.exp (szegoInfinityExponentCap G Lcap)*
      Real.exp (physicalSzegoExponentCap δ Kmax Lcap)*Real.sqrt (Real.sqrt (3*endpointRMax C))
    let κ := exteriorRayDecayCoeff (endpointUMin C) (2*endpointRMax C)
      (endpointBMin C E) (endpointRMax C)/(Q.U*Q.V)^(3/2:ℝ)
    let φ := fun z : ℂ => phaseWithRoot a (p 2) (p 3) (p 4) (p 5) ε z (curvedRoot a b χ z)
    (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ (D.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ))∈curvedCut b χ) →
    ∃ T : D7CircleTrace q ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G),
      T.Nu=actualD7OuterUnit a b d χ (deriv χ) w ∧
      T.Nl=actualD7OuterUnit a b d χ (deriv χ) (conj w) ∧
      T.F=actualD7HalfWeightUnit d w ∧
      T.l=chart w ∧ T.θ=(chart w).arg ∧ T.S=d7CircleTableSector (chart w).arg ∧
      T.f=Complex.exp (weightLog d w) ∧ T.φ=φ w ∧
      (T.inside=true ↔ physicalSameRadiusExitWedge chart (cartPoint a b) Complex.I 1 (2*ρ) w) ∧
      d7CircleUpper T=actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ w ∧
      T.Pl=lowerParametrixReflection
        (actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ) (conj w) := by
  classical
  intro a b ε q G K κ φ hBranch hAxis
  let A := exteriorPhaseRayPoint a b 1 0
  have hCenter : A=cartPoint a b := by simp [A,exteriorPhaseRayPoint,cartPoint,mul_comm]
  have hwA : ‖w-A‖=ρ := by rwa [hCenter]
  let l := chart w
  let θ := l.arg
  let ζ := ((q^(2/3:ℝ):ℝ):ℂ)*l
  let sector := d7CircleTableSector θ
  let Nu := actualD7OuterUnit a b d χ (deriv χ) w
  let Nl := actualD7OuterUnit a b d χ (deriv χ) (conj w)
  let F := actualD7HalfWeightUnit d w
  let f := Complex.exp (weightLog d w)
  let P := actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ
  let inside := decide (physicalSameRadiusExitWedge chart (cartPoint a b) Complex.I 1 (2*ρ) w)
  have hq : 0<q := by
    dsimp [q]
    exact_mod_cast hn
  obtain ⟨PD,haMax,hbMax,hRMax⟩ := saddleParamDomain_inputs hE hp
  have huMin : endpointUMin C≤p 2 := by simpa [parameterLower] using hp.1.1 (2:Fin 7)
  have hbMin : endpointBMin C E≤p 1 := by simpa [parameterLower] using hp.1.1 (1:Fin 7)
  have hUmax : p 2+p 3+p 0≤2*endpointRMax C := by linarith only [PD.R_eq,hRMax,haMax]
  have hσU : (1:ℝ)=1 ∨ (1:ℝ)= -1 := Or.inl rfl
  have hwU : ‖w-cartPoint (p 0) ((1:ℝ)*p 1)‖=ρ := by simpa only [one_mul] using hw
  obtain ⟨_,hNu,hNui,hF,hFi,hf⟩ :=
    actual_d7_circle_value_caps (σ:=1) HT HS hL hσU hρ hρb hbMax hM hwU hOff
  have hwR : w∈closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm,hwA]
    linarith only [hρ,hρR]
  have hwNorm := DC.forward_norm_le_dist_tip hwR
  rw [hwA] at hwNorm
  have hwS : chart w∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    refine hwNorm.trans (?_ : Q.U*ρ≤Q.S)
    exact (mul_le_mul_of_nonneg_left (by linarith only [hρ]) Q.U_pos.le).trans hρS
  have hS : 0≤Q.S := (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le
  have H := DC.distortion 0 (mem_closedBall_self hS) (chart w) hwS
  rw [D.zero,DC.left w hwR hwS,hwA,sub_zero] at H
  have hl : Q.V⁻¹*ρ≤‖l‖ := by
    have HH : ρ/Q.V≤‖l‖ := (div_le_iff₀ Q.V_pos).2 (by simpa only [l,mul_comm] using H)
    simpa only [div_eq_mul_inv,mul_comm] using HH
  have hTable := d7Circle_upper_model_scaled_table_guards true hSlit hq
  have hθ : d7SectorAngle sector θ := by
    simpa only [d7UpperModelPoint,ite_true,sector,θ,l] using hTable.2.2.1
  have hPol : ζ=(‖ζ‖:ℂ)*d7Phase θ := by
    simpa only [d7UpperModelPoint,ite_true,ζ,θ,l] using hTable.2.2.2
  have hInside : inside=true ↔ physicalSameRadiusExitWedge chart (cartPoint a b) Complex.I 1 (2*ρ) w := by
    simp only [inside,decide_eq_true_eq]
  have hSigned (hIn : physicalSameRadiusExitWedge chart (cartPoint a b) Complex.I 1 (2*ρ) w) :
      (φ w).re≤ -(κ*ε*ρ^(3/2:ℝ)) := by
    have hIn' : physicalSameRadiusExitWedge chart A ((1:ℂ)*Complex.I) 1 (2*ρ) w := by
      simpa only [hCenter,one_mul] using hIn
    exact actual_d7_phase_cap_on_true_wedge (Or.inl rfl : (1:ℝ)=1 ∨ 1= -1) D DC
      hU hρ hρR hρS hρ₁ (endpointUMin_pos C) huMin PD.h_pos.le PD.R_pos hε PD.a_nonneg
      (endpointBMin_pos hE) hbMin hbMax hUmax PD.a_eq PD.b_sq PD.R_eq PD.lam_eq
      hBranch hAxis hwA hSlit hIn'
  have hReflection : (Nl : Mat)=d7Reflection false (Nu : Mat) := by
    have HOff := hOff
    rw [hχ] at HOff
    have H := actualPhysicalOuterModel_at_conj hE hX hp hd hda HOff
    have H' :
        reflectedOuterModelData a b χ (deriv χ) (weightLog d) (conj w)=
          (reflectedOuterModelData a b χ (deriv χ) (weightLog d) w).map conj := by
      rw [hχ]
      exact H
    change (↑(actualD7OuterUnit a b d χ (deriv χ) (conj w)) : Mat)=
      d7Reflection false (↑(actualD7OuterUnit a b d χ (deriv χ) w) : Mat)
    rw [(actualD7OuterUnit_value a b d χ (deriv χ) (conj w)).1,
      (actualD7OuterUnit_value a b d χ (deriv χ) w).1]
    simpa [reflectedOuterModelData,d7Reflection,d7ReflectionGauge,d7EntryConj] using H'
  have hP : P w=d7ShiftExit inside (d7PhysicalParametrix Nu F sector ζ θ)
      (d7ExitCoefficient f (φ w) q) := by rfl
  have hLower : lowerParametrixReflection P (conj w)=d7Reflection false
      (d7ShiftExit inside (d7PhysicalParametrix Nu F sector ζ θ)
        (d7ExitCoefficient f (φ w) q)) := by
    rw [lowerParametrixReflection_at_conj,←hP]
    simp [d7Reflection,d7ReflectionGauge,d7EntryConj]
  let T : D7CircleTrace q ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G) :=
    { Nu := Nu, F := F, Nl := Nl, S := sector, z := ζ, l := l, θ := θ,
      f := f, φ := φ w, inside := inside, Pl := lowerParametrixReflection P (conj w),
      hscale := rfl, hl := hl, hθ := hθ, hpolar := hPol,
      hNu := hNu, hNui := hNui, hF := hF, hFi := hFi, hf := hf,
      hphase := fun h => hSigned (hInside.1 h), hNl := hReflection, hPl := hLower }
  exact ⟨T,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hInside,hP.symm,rfl⟩

end

#print axioms Nuttall.DeficitI.actual_d7_paired_circle_trace

end Nuttall.DeficitI
