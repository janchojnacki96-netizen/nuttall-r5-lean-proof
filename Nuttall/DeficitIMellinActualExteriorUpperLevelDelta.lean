import Nuttall.DeficitIMellinActualLevelParity
import Nuttall.DeficitIMellinActualExteriorVerticalDelta

/-! Use B's literal upper level on both exterior rays. The single
normal sequence, its four actual bank limits, and their L²
bounds come from the already verified arbitrary-level theorem.
Only the physical jump multiplier is rewritten by parity. -/

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.PhysicalVerticalJumpBound Nuttall.DeficitI.PhysicalVerticalOuterBound
open Nuttall.DeficitI.JumpAlgebra
open scoped Topology ENNReal Matrix

noncomputable section
set_option autoImplicit false

theorem actual_mellin_exterior_fourBank_sequence_and_verticalDelta_upper_level
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (hp : 0<p) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M : ℝ} {χ : ℝ→ℝ}
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (c : Fin p → ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let ell := upperVerticalGConstant a u h R lam ε
    PhaseData a b u h R lam ε →
    (2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2))) →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)
    (∀ j < p, Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0) →
    let Z (i : Bool) (s : ℝ) := physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s
    let H (i : Bool) := physicalMellinY₂HeightPart q p a b d ε χ c
      (physicalMellinOffRayHeights b (physicalMellinBankSign i))
    let Δ (i : Bool) (s : ℝ) :=
      let σ := physicalMellinBankSign i
      physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h R lam ε σ d (q:ℝ) s
    ∃ v : Bool → Bool → CauchyArcL2, ∃ k : ℕ → ℝ, Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      let Y (i j : Bool) (s : ℝ) := v i j s+H i (Z i s)
      let r (i j : Bool) (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
        (Z i s) (Y i j s)
      let rv (i j : Bool) (s : ℝ) := physicalMellinExteriorVecWithY₂ q p a b u h R lam d ε χ c ell
        (Z i s) (Y i j s)
      (∀ᵐ s ∂(volume.restrict (Ioi ρ)),
        (∀ i j : Bool, Tendsto (fun n => physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
            (physicalMellinTailPoint a b (physicalMellinBankSign i) (-physicalMellinBankSign j*k n) s))
            atTop (𝓝 (r i j s))) ∧
        (∀ i : Bool, rv i true s = rv i false s ᵥ* (1+Δ i s))) ∧
      ∀ i j : Bool, MemLp (fun s => (r i j s).1) 2 (volume.restrict (Ioi ρ)) ∧
        MemLp (fun s => (r i j s).2) 2 (volume.restrict (Ioi ρ)) := by
  intro ε d ρ Kmax U ell DP hsolve HT HS γ g hMom Z H Δ
  obtain ⟨v,k,hk,hAE,hLp⟩ :=
    actual_mellin_exterior_fourBank_sequence_and_jump (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
      hq hq₁ hp t hX hDegree c ell DP HT HS hMom
  have hρ : 0<ρ := by
    have hqR : (1:ℝ)<q := by exact_mod_cast hq₁
    exact div_pos zero_lt_one (sq_pos_of_pos (Real.log_pos hqR))
  refine ⟨v,k,hk,?_,hLp⟩
  filter_upwards [hAE,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=ρ))] with s hBoth hs
  refine ⟨hBoth.1,?_⟩
  intro i
  have hσ : physicalMellinBankSign i=1 ∨ physicalMellinBankSign i= -1 := by
    cases i <;> simp [physicalMellinBankSign]
  have hδ := physicalMellinExteriorRayJump_sub_one_eq_calibratedVerticalDelta (q:=q) (p:=p)
    (d:=d) (χ:=χ) DP (hρ.trans (mem_Ioi.mp hs)) hσ hDegree hsolve
  have hJ : physicalMellinExteriorRayJump q a b u h R lam d ε χ ell (Z i s)=1+Δ i s := by
    change physicalMellinExteriorRayJump q a b u h R lam d ε χ
      (upperVerticalGConstant a u h R lam ε) (Z i s) = 1+Δ i s
    rw [physicalMellinExteriorRayJump_upper_level_eq_calibrated
      (q:=q) (p:=p) DP.u_pos DP.h_pos hDegree,add_comm]
    apply sub_eq_iff_eq_add.mp
    exact hδ
  exact (hBoth.2 i).trans (by rw [hJ])

end

end Nuttall.DeficitI
