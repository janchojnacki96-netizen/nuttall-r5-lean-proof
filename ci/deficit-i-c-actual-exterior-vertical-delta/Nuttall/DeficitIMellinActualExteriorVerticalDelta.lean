import Nuttall.DeficitIMellinActualCircleRayInterface
import Nuttall.DeficitIMellinActualExteriorWeightPhase
import Nuttall.DeficitIMellinActualExteriorFourBankTrace

/-! The physical B44b exterior mismatch is the exact jump minus
identity of the literal normalized D1 row on its common four-bank
sequence. The equality is not a claim about a circle's inner row. -/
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

/-- On the literal D8 exterior point, the calibrated physical
row's jump minus identity is the B44b mismatch, not a conjugate
or an absolute-value comparison. -/
theorem physicalMellinExteriorRayJump_sub_one_eq_calibratedVerticalDelta
    {q p : ℕ} {a b u h R lam d ε σ s : ℝ} {χ : ℝ→ℝ}
    (DP : PhaseData a b u h R lam ε) (hs : 0 < s) (hσ : σ=1 ∨ σ= -1)
    (hp : (q:ℝ)*lam=(p:ℝ))
    (hsolve : 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2))) :
    physicalMellinExteriorRayJump q a b u h R lam d ε χ
      (calibratedMellinLevel a u h R lam ε) (physicalMellinTailPoint a b σ 0 s)-1 =
      physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h R lam ε σ d (q:ℝ) s := by
  rw [physicalMellinTailPoint_eq_exteriorPhaseRayPoint_add,Complex.ofReal_zero,add_zero]
  apply physicalMellinExteriorRayJump_sub_one_eq_verticalDelta
  exact physicalMellinExpWeight_mul_outer_square_eq_exteriorPhase (p:=p) DP.u_pos DP.h_pos
    DP.b_pos hs hσ DP.a_eq DP.b_sq hp hsolve

/-- The same common actual four-bank sequence, same coefficient
row and same HS/HT now have the literal \(I+\Delta\) jump on
each whole exterior arm. L² is retained for the limiting rows. -/
theorem actual_mellin_exterior_fourBank_sequence_and_verticalDelta
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (hp : 0<p) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M : ℝ} {χ : ℝ→ℝ}
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (c : Fin p → ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let ell := calibratedMellinLevel a u h R lam ε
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
    rw [add_comm]
    apply sub_eq_iff_eq_add.mp
    exact hδ
  exact (hBoth.2 i).trans (by rw [hJ])

end

#print axioms Nuttall.DeficitI.physicalMellinExteriorRayJump_sub_one_eq_calibratedVerticalDelta
#print axioms Nuttall.DeficitI.actual_mellin_exterior_fourBank_sequence_and_verticalDelta

end Nuttall.DeficitI
