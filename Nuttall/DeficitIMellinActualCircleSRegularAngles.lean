import Nuttall.DeficitIMellinActualSelectedCircleS
import Nuttall.DeficitIActualOriginalSourceCircleAngles
import Nuttall.DeficitILensEndpointActualExit

/-! Finite exceptional set for the literal physical S row, distinct
from the Airy P sector table. In particular the lower S comes
from its own true chart and the same arbitrary physical row c,
not by reflecting the unknown coefficient vector. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensEndpointActualExit
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- A good angle on the actual tip circle has an ordinary S
germ. The original source angles are supplied by the checked
common-radius geometric theorem, and both lip exits are generated
on the same chart used in S. -/
theorem actual_mellin_circle_S_finite_regular_angles
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M σ dlo dhi : ℝ} {χ : ℝ→ℝ}
    (c : Fin p→ℂ) (ell : ℂ) (tipUpper : Bool)
    (hSign : σ=(if tipUpper then 1 else -1))
    (Q : Scales) {Lc chart F₁ F₂ : ℂ→ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a (σ*b)) Lc Q.R Q.S dlo dhi Q.K)
    (DC : Chart Q (cartPoint a (σ*b)) chart F₁ F₂ D.Z D.Z₁ σ)
    (hU : Q.U=(10/9:ℝ)*dhi) (hdhi : 0<dhi) (hC₁ : 2*dhi≤Q.C₁)
    (hAxis : ∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ))∈curvedCut b χ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let A := cartPoint a (σ*b)
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let γ := cauchyCirclePoint (d8CircleCenter a b tipUpper) (d8CircleRadial tipUpper) ρ
    let S (z : ℂ) := physicalMellinLensRow (endpointCircleLensRegion tipUpper (chart z))
      q p a b u h R lam d ε χ c ell z
    PhaseData a b u h R lam ε →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    ρ<b → ρ<Q.R → Q.C₁*ρ≤Q.S →
    (Ico 0 (2*Real.pi) ∩ γ ⁻¹' range (physicalMomentPoint a b χ)).Finite →
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ θ∈Ico 0 (2*Real.pi) \ bad,
      γ θ∉range (physicalMomentPoint a b χ) ∧ ContinuousAt S (γ θ) := by
  intro ε d ρ A Kmax U γ S DP HT HS hρb hρR hCutρ hSource
  have hqR : (1:ℝ)<q := by exact_mod_cast hq₁
  have hρ : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos (Real.log_pos hqR))
  have hCenter : d8CircleCenter a b tipUpper=A := by
    cases tipUpper <;> apply Complex.ext <;>
      simp [A,hSign,d8CircleCenter,cauchyD8CircleCenter]
  have hCircle (θ : ℝ) : ‖γ θ-A‖=ρ := by
    rw [←hCenter]
    exact cauchyCirclePoint_norm_sub_center (d8CircleRadial_unit tipUpper) hρ.le _ _
  have hExit₀ (j : Bool) : ∃ r : ℝ, r∈Icc 0 (Q.C₁*ρ) ∧ ‖D.Z (lensRay j r)-A‖=ρ := by
    obtain ⟨r,h0,h1,_,_,hNorm,_,_,_⟩ := physical_lens_ray_first_exit D j hdhi hC₁ hρ hCutρ
    exact ⟨r,⟨h0.le,h1.le⟩,hNorm⟩
  choose rExit hExit using hExit₀
  let lip := Set.range (fun j : Bool => D.Z (lensRay j (rExit j)))
  have hLip : lip.Finite := Set.finite_range _
  let turn := Ico (0:ℝ) (2*Real.pi)
  have hLipAng : (turn ∩ γ ⁻¹' lip).Finite :=
    cauchyCircle_finite_contact_angles (d8CircleRadial_unit tipUpper) hρ (hLip.inter_of_left _)
  refine ⟨(turn ∩ γ ⁻¹' range (physicalMomentPoint a b χ)) ∪ (turn ∩ γ ⁻¹' lip),
    hSource.union hLipAng,?_⟩
  intro θ hθ
  have hOff : γ θ∉range (physicalMomentPoint a b χ) :=
    fun H => hθ.2 (Or.inl ⟨hθ.1,H⟩)
  have hOffLip (j : Bool) (he : γ θ=D.Z (lensRay j (rExit j))) : False :=
    hθ.2 (Or.inr ⟨hθ.1,⟨j,he.symm⟩⟩)
  refine ⟨hOff,?_⟩
  exact (actual_mellin_selected_S_radial_sides hq hq₁ t hX c ell tipUpper hSign Q D DC
    hU hdhi hC₁ hAxis rExit hOffLip DP HT HS hρb hρR hCutρ (hCircle θ) hOff hExit).2.1

end

#print axioms Nuttall.DeficitI.actual_mellin_circle_S_finite_regular_angles

end Nuttall.DeficitI
