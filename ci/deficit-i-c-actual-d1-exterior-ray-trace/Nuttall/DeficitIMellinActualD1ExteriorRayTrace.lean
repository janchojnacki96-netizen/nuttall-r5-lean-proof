import Nuttall.DeficitIMellinActualY2RayTraceMeasurable
import Nuttall.DeficitIMellinActualExteriorTraceSequence

/-! Close exactly the fixed-row far-ray sequence/L² link with no
extra assumption about trace measurability. The original D1 row
and both the source and target normalization are unchanged. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterLog
open scoped Topology ENNReal

noncomputable section

set_option autoImplicit false

/-- On the exact D1 moment row, for either outward ray and either
physical bank, a canonical positive normal sequence has the
specified scalar Y₂ limit and the associated actual exterior
limit. Both exterior entries are L² on the far arclength tail.
No full nontangential or entire contour trace is asserted. -/
theorem actual_mellin_exterior_tail_memLp_of_D1_moments
    {q p : ℕ} (hq : 0<q) (hp : 0<p) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M σ τ : ℝ} {χ : ℝ→ℝ}
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (c : Fin p → ℂ) (ell : ℂ)
    (hσ : σ=1 ∨ σ= -1) (hτ : τ=1 ∨ τ= -1) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    PhaseData a b u h R lam ε →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)
    (∀ j < p, Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0) →
    let H := physicalMellinY₂HeightPart q p a b d ε χ c (physicalMellinOffRayHeights b σ)
    ∃ v : CauchyArcL2, ∃ k : ℕ → ℝ, Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      let Y (s : ℝ) := v s+H (physicalMellinTailPoint a b σ 0 s)
      let r (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
        (physicalMellinTailPoint a b σ 0 s) (Y s)
      AEStronglyMeasurable Y (volume.restrict (Ioi (0:ℝ))) ∧
      (∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        Tendsto (fun n => physicalMellinY₂ q p a b d ε χ c
          (physicalMellinTailPoint a b σ (-τ*k n) s)) atTop (𝓝 (Y s))) ∧
      ∃ T : ℝ, 1≤T ∧
        AEStronglyMeasurable r (volume.restrict (Ioi T)) ∧
        (∀ᵐ s ∂(volume.restrict (Ioi T)),
          Tendsto (fun n => physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
            (physicalMellinTailPoint a b σ (-τ*k n) s)) atTop (𝓝 (r s))) ∧
        MemLp (fun s => (r s).1) 2 (volume.restrict (Ioi T)) ∧
        MemLp (fun s => (r s).2) 2 (volume.restrict (Ioi T)) := by
  intro ε d ρ Kmax U DP HT HS γ g hMom H
  obtain ⟨v,k,hk,hMeas,hY⟩ :=
    actual_mellin_Y₂_ae_normal_sequence_with_measurable_limit
      (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M) hq t hX c hσ hτ HT HS
  have hFar := actual_mellin_source_D7_farField
    (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M) hq t hX c HT HS hMom
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hρ : 0≤ρ := by dsimp only [ρ]; positivity
  refine ⟨v,k,hk,hMeas,hY,?_⟩
  exact actual_mellin_exterior_tail_memLp_of_Y₂_sequence (q:=q)
    hp DP hDegree hd hρ hσ hτ HT HS c ell hFar k hk
    (fun s => v s+H (physicalMellinTailPoint a b σ 0 s)) hMeas hY

end

#print axioms Nuttall.DeficitI.actual_mellin_exterior_tail_memLp_of_D1_moments

end Nuttall.DeficitI
