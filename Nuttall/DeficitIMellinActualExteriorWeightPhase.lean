import Nuttall.DeficitICurvedRootExteriorPhaseRay
import Nuttall.DeficitIPhysicalMellinExteriorGLevel
import Nuttall.DeficitIMellinActualNormalizedRow

/-! Literal same-gauge vertical jump exponent. The upper companion
logarithm contributes one full integer period after multiplication
by q; the lower branch contributes zero. No conjugation argument. -/
namespace Nuttall.DeficitI

open Complex
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.OuterLog

noncomputable section

set_option autoImplicit false

/-- The §5 level with its actual, not freely chosen, imaginary part. -/
def calibratedMellinLevel (a u h R lam ε : ℝ) : ℂ :=
  (orientedMellinLevel a u h R lam ε:ℂ)-(lam:ℂ)*(Real.pi:ℂ)*I

private theorem exterior_exp_period {q p : ℕ} {lam σ : ℝ} (φ : ℂ)
    (hσ : σ=1 ∨ σ= -1) (hp : (q:ℝ)*lam=p) :
    Complex.exp ((q:ℂ)*(φ+((σ:ℂ)+1)*(lam:ℂ)*(Real.pi:ℂ)*I))=
      Complex.exp ((q:ℂ)*φ) := by
  have hCP : (q:ℂ)*(lam:ℂ)=(p:ℂ) := by exact_mod_cast hp
  apply (Complex.exp_eq_exp_iff_exists_int).2
  rcases hσ with hS|hS
  · refine ⟨(p:ℤ),?_⟩
    rw [hS]
    push_cast
    linear_combination (2*(Real.pi:ℂ)*I)*hCP
  · refine ⟨0,?_⟩
    rw [hS]
    push_cast <;> ring

/-- On either literal ray, the same D1 full weight and the same
gauge E used by the actual exterior row give the B44b scalar.
This uses positive arclength, not a claim about the tip value. -/
theorem physicalMellinExpWeight_mul_outer_square_eq_exteriorPhase
    {q p : ℕ} {a b u h R lam d ε σ s : ℝ} {χ : ℝ→ℝ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hs : 0<s)
    (hσ : σ=1 ∨ σ= -1) (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hp : (q:ℝ)*lam=p)
    (hsolve : 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2))) :
    let w := exteriorPhaseRayPoint a b σ s
    let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ
      (calibratedMellinLevel a u h R lam ε) w
    physicalMellinExpWeight q d ε w*E*E =
      Complex.exp (weightLog d w)*
        Complex.exp ((q:ℂ)*exteriorPhysicalPhase a b u h R lam ε σ w) := by
  intro w E
  let T := exteriorPhaseRoot a b σ w
  let v := rootSheet a u w T
  let m := rootSheet a u w (-T)
  let G := localG u h R lam ε w v
  let Gm := orientedG u h R lam ε (-1) w m
  let φ := exteriorPhysicalPhase a b u h R lam ε σ w
  let ell := calibratedMellinLevel a u h R lam ε
  let V := physicalMellinPotential ε w
  let L := (orientedMellinLevel a u h R lam ε:ℂ)
  let C := ((σ:ℂ)+1)*(lam:ℂ)*(Real.pi:ℂ)*I
  have hRoot : curvedRoot a b χ w=T := curvedRoot_eq_exteriorPhaseRoot_on_ray hb hs hσ
  have hGp : orientedG u h R lam ε 1 w v=G := by
    simp only [orientedG,G,localG,one_mul]
  have hSum : G+Gm=V+L := by
    rw [←hGp]
    exact physical_exterior_orientedG_sum_eq_mellin_potential hu hh hb hs.le hσ ha hb₂ hsolve
  have hDiff : φ=G-Gm-((lam*σ*Real.pi:ℝ):ℂ)*I := by
    rw [←hGp]
    exact exteriorPhysicalPhase_eq_oriented_sub_period hu hb hs.le hσ
  have hLevel : ell=L-(lam:ℂ)*(Real.pi:ℂ)*I := rfl
  have hPhase : 2*G-V-ell=φ+C := by
    rw [hLevel]
    dsimp only [C]
    push_cast at hDiff
    linear_combination hSum-hDiff
  have hGauge : E=Complex.exp ((q:ℂ)*(G-ell/2)) := by
    unfold E physicalMellinOuterExponential
    rw [hRoot]
    simp only [Complex.ofReal_natCast] <;> rfl
  rw [hGauge]
  change Complex.exp (weightLog d w-(q:ℂ)*V)*
      Complex.exp ((q:ℂ)*(G-ell/2))*Complex.exp ((q:ℂ)*(G-ell/2))=
    Complex.exp (weightLog d w)*Complex.exp ((q:ℂ)*φ)
  calc
    _ = Complex.exp (weightLog d w+(q:ℂ)*(2*G-V-ell)) := by
      rw [←Complex.exp_add,←Complex.exp_add]
      congr 1
      ring
    _ = Complex.exp (weightLog d w)*Complex.exp ((q:ℂ)*φ) := by
      rw [hPhase,Complex.exp_add]
      exact congrArg (fun z : ℂ => Complex.exp (weightLog d w)*z) (exterior_exp_period φ hσ hp)

end

#print axioms Nuttall.DeficitI.physicalMellinExpWeight_mul_outer_square_eq_exteriorPhase

end Nuttall.DeficitI
