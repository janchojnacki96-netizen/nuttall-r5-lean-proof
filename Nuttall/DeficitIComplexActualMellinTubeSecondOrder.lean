import Nuttall.DeficitISzegoPhysicalTubeSecondOrder
import Nuttall.DeficitIMellinScalarSaddle
import Nuttall.DeficitISecondOrderSignBridge
import Nuttall.DeficitIComplexMellinLabels

/-! The actual determinant labels and the physical saddle feed the
same-anchor cubic HT/HS construction. No contour or coefficient is chosen. -/

namespace Nuttall.DeficitI

open Complex Filter Set Metric
open scoped Topology
open MellinScalarSaddle RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open RightStripGlobalGraphRegular SzegoRegularizedTrace
open CurvedRoot PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open OuterLog

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1800000 in
theorem exists_complex1400_actual_mellin_tube_secondOrder_same_anchor
    {η Xr : ℝ} (hη : 0 < η) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E := mellinEpsilonUpper 1400
    RightAnchor C E Xr →
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧
    ∀ M : ℝ, 0 < M →
    ∀ᶠ q : ℕ in atTop,
      ∀ p : ℕ, q < p → p ≤ q+⌊(q:ℝ)/secondOrderWindowDenom η (q:ℝ)⌋₊ →
        ∀ t : ℝ, 0 ≤ t → thetaScale t ≤ (1400:ℝ)*(q:ℝ) →
          let X := thetaScale t
          let lam := (p:ℝ)/(q:ℝ)
          ∃ (hq : 0 < q) (hX : 0 < X) (a b u h R : ℝ),
            let ε := (mellinW q X hq hX)⁻¹
            let d := 4*(q:ℝ)*ε
            let ρ := 1/(Real.log (q:ℝ))^3
            let χ := closedZeroCoordinate a b u h R lam ε Xr
            let Kmax := Xr+endpointRMax C
            let U := physicalCutTube (curvedCut b χ) (M*ρ)
            (q:ℝ)*lam=(p:ℝ) ∧ 1 ≤ lam ∧ lam ≤ 1+1/secondOrderWindowDenom η (q:ℝ) ∧
            0 < ε ∧ 0 < d ∧ 128 < d*a ∧
            h=lam*R/(2+ε*R) ∧ u=R-h ∧ a=u-h ∧ b^2=4*u*h ∧
            2/R=1+ε*(Real.log u+1-C) ∧
            (![a,b,u,h,R,lam,ε] : PhaseParameterVector) ∈ saddleParamDomain C E ∧
            PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) ∧
            SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
              (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
              U (physicalWeightLogDomain d) (physicalSzegoGuard a) := by
  intro C E hAnchor
  obtain ⟨δ,L,hδ,hL,hTube⟩ :=
    actualPhysicalSzegoTube_with_clearance_secondOrder_eventually_of_anchor
      (A₀:=1400) (by norm_num) hη hAnchor
  refine ⟨δ,L,hδ,hL,?_⟩
  intro M hM
  filter_upwards [hTube M hM, eventually_secondOrder_window_rank_cap η, eventually_gt_atTop (1:ℕ)] with q hAt hCap hq₁
  intro p hqp hpr t ht hXq X lam
  let D := secondOrderWindowDenom η (q:ℝ)
  have hq : 0 < q := zero_lt_one.trans hq₁
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqR₁ : (1:ℝ) < q := by exact_mod_cast hq₁
  have hπ : Real.pi ≤ X := by
    change Real.pi ≤ Real.pi*Real.exp (4*t)
    exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp (by linarith only [ht]))
  have hX : 0 < X := Real.pi_pos.trans_le hπ
  have hD : 0 < D := by
    by_contra! hDn
    have hf : ⌊(q:ℝ)/D⌋₊ = 0 :=
      Nat.floor_of_nonpos (div_nonpos_of_nonneg_of_nonpos hqR.le hDn)
    have hpr' : p ≤ q+⌊(q:ℝ)/D⌋₊ := hpr
    rw [hf,add_zero] at hpr'
    exact (not_le_of_gt hqp) hpr'
  have h3 : 3*p ≤ 4*q := (Nat.mul_le_mul_left 3 hpr).trans hCap
  have h3R : (3:ℝ)*(p:ℝ) ≤ 4*(q:ℝ) := by exact_mod_cast h3
  have hLamBox : lam ≤ (4/3:ℝ) := (div_le_iff₀ hqR).2 (by linarith only [h3R])
  have hqpR : (q:ℝ) < (p:ℝ) := by exact_mod_cast hqp
  have hLamLo : 1 ≤ lam :=
    (le_div_iff₀ hqR).2 (by simpa only [one_mul] using hqpR.le)
  have hprR : (p:ℝ) ≤ (q:ℝ)+(⌊(q:ℝ)/D⌋₊:ℝ) := by
    exact_mod_cast hpr
  have hF : (⌊(q:ℝ)/D⌋₊:ℝ) ≤ (q:ℝ)/D :=
    Nat.floor_le (div_nonneg hqR.le hD.le)
  have hLamHi : lam ≤ 1+1/D := by
    apply (div_le_iff₀ hqR).2
    calc
      (p:ℝ) ≤ (q:ℝ)+(⌊(q:ℝ)/D⌋₊:ℝ) := hprR
      _ ≤ (q:ℝ)+(q:ℝ)/D := add_le_add (le_refl (q:ℝ)) hF
      _ = (1+1/D)*(q:ℝ) := by ring
  have hDegree : (q:ℝ)*lam=(p:ℝ) := by
    dsimp only [lam]
    field_simp [hqR.ne'] <;> ring
  let ε := (mellinW q X hq hX)⁻¹
  have hε : 0 < ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hd : 0 < 4*(q:ℝ)*ε := mul_pos (mul_pos (by norm_num) hqR) hε
  obtain ⟨R,hR,_,hu,hb,hS,hU,hA,hB,hSolve⟩ :=
    exists_scalar_saddle (C:=C) (lam:=lam) (ε:=ε) (zero_lt_one.trans_le hLamLo) hLamBox hε.le
  let a := scalarA lam ε R
  let b := scalarB lam ε R
  let u := scalarU lam ε R
  let h := scalarH lam ε R
  obtain ⟨hP,HT,HS,_⟩ :=
    hAt hq (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam)
      hX hπ hXq hR hu hb.le hLamLo hLamHi hS hU hA hB hSolve
  have hρ : 0 ≤ 1/(Real.log (q:ℝ))^3 := by positivity [Real.log_pos hqR₁]
  have hClear : 128 < (4*(q:ℝ)*ε)*a := by
    have h₀ := HT.guarded_disk_margin
    have hh := mul_nonneg hd.le hρ
    nlinarith only [h₀,hh]
  exact ⟨hq,hX,a,b,u,h,R,hDegree,hLamLo,hLamHi,hε,hd,hClear,
    hS,hU,hA,hB,hSolve,hP,HT,HS⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_complex1400_actual_mellin_tube_secondOrder_same_anchor
