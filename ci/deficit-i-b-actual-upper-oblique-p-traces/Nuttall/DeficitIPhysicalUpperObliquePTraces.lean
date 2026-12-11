import Nuttall.DeficitIPhysicalUpperLowerRightPAnalytic
import Nuttall.DeficitIPhysicalUpperVerticalPDet
import Mathlib.Topology.Instances.Matrix

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open CurvedRoot CurvedQuarterRoot OuterLog OuterModel PhysicalCutClearance
open SzegoLocalTubeBound SzegoRegularizedTrace SzegoInfinity JumpAlgebra
open Airy Airy.Saddle
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1400000 in
theorem physical_upper_oblique_P_ordinary_traces
    {a b Xr δ Kmax d ρ M L η B G r s dlo dhi K q : ℝ} {χ χ' : ℝ → ℝ}
    {U V W : Set ℂ} {A : ℂ} {Lchart : ℂ → ℂ}
    (hd : 0 < d) (hρ : 0 ≤ ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ χ' (weightLog d) U V W)
    (Z : PhysicalEndpointInverseCertificate A Lchart r s dlo dhi K)
    {l₀ : ℂ} (hl₀ : l₀ ∈ closedBall (0:ℂ) s)
    (hOff : Z.Z l₀ ∉ curvedCut b χ) (hClear : 128 < d*(Z.Z l₀).re)
    (upper : Bool) :
    let ray := if upper then Ray.upperOblique else Ray.lowerOblique
    let ζ := fun l : ℂ => ((q^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun l => weightLog d (Z.Z l)
    let fhalf := fun l => Complex.exp (Glog l/2)
    let N := fun l => outerModel (szegoInfinity a b χ χ' (weightLog d))
      (curvedGamma a b χ (Z.Z l)) (szegoFunction a b χ χ' (weightLog d) (Z.Z l))
    let P := fun side l =>
      N l * d7Weight (fhalf l) * d7B0Inverse (ζ l) (ζ l).arg *
      physicalAiryMatrix (ζ l) (if side then ray.plusSide else ray.minusSide) *
      d7RightInverse (ζ l) (ζ l).arg * d7WeightInverse (fhalf l)
    ζ l₀ ∈ slitPlane →
    ∀ side : Bool, (∀ i j, AnalyticAt ℂ (fun l => P side l i j) l₀) ∧
      ContinuousAt (P side) l₀ ∧ (P side l₀).det ≠ 0 := by
  intro ray ζ Glog fhalf N P hSlit side
  let sec := if side then ray.plusSide else ray.minusSide
  have hFplus (l : ℂ) :
      d7Weight (fhalf l) = Matrix.diagonal
        (![Complex.exp (Glog l/2), Complex.exp (-(Glog l/2))] : Fin 2 → ℂ) := by
    dsimp only [fhalf]
    rw [Complex.exp_neg]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hFminus (l : ℂ) :
      d7WeightInverse (fhalf l) = Matrix.diagonal
        (![Complex.exp (-(Glog l/2)), Complex.exp (Glog l/2)] : Fin 2 → ℂ) := by
    dsimp only [fhalf]
    rw [Complex.exp_neg]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hEntry (i j : Fin 2) : AnalyticAt ℂ (fun l => P side l i j) l₀ := by
    dsimp only [P]
    simp_rw [hFplus,hFminus]
    exact physical_upper_fixed_sector_P_entry_analyticAt sec hd hρ HT HS Z hl₀ hSlit hOff hClear i j
  refine ⟨hEntry,?_ ,?_⟩
  · apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (hEntry i j).continuousAt
  · let Pbase := N l₀ * d7Weight (fhalf l₀) * d7B0Inverse (ζ l₀) (ζ l₀).arg *
        physicalAiryMatrix (ζ l₀) .lowerRight * d7RightInverse (ζ l₀) (ζ l₀).arg *
        d7WeightInverse (fhalf l₀)
    have hEq : (P side l₀).det = Pbase.det := by
      simp only [P,Pbase,Matrix.det_mul,physicalAiryMatrix_det,mul_one]
    have hDet : Pbase.det ≠ 0 := by
      dsimp only [Pbase]
      rw [hFplus,hFminus]
      exact physical_upper_vertical_unshifted_P_det_ne_zero
        (a:=a) (b:=b) (d:=d) (χ:=χ) (χ':=χ') (w:=Z.Z l₀) (slitPlane_ne_zero hSlit)
    rw [hEq]
    exact hDet

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_oblique_P_ordinary_traces
