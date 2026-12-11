import Nuttall.DeficitIPhysicalUpperVerticalAllNearbyH
import Nuttall.DeficitIPhysicalUpperStrictHAnalytic
import Nuttall.DeficitIPhysicalUpperHCompleteMorera

/-! Actual local analytic completion of the upper physical vertical
seam. Both the ordinary all-centers extension and the strict-side
analytic branches come from the same physical Y, gauges and chart. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set MeasureTheory TruncatedDeformation HomogeneousRow
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.SzegoInfinity Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LocalGDerivative Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1600000 in
theorem physical_upper_vertical_actual_H_holomorphic_completion
    {n q : ℕ} (c₀ : Fin n → ℂ) (hq : 0 < q) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam t δ M L η₀ C G₀ r s dlo dhi K δcut Kmax ρ M_cut : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} {Lchart : ℂ → ℂ}
    (Z : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (gVert : ℝ → ℂ)
    (hu : 0 < u) (hh : 0 < h) (ht : 0 < t)
    (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hl₀ : gVert t ∈ ball (0:ℂ) s) (hRe : 0 < (gVert t).re) (hIm : (gVert t).im < 0)
    (hVert : Z.Z (gVert t) = cartPoint a (b+t)) (hTube : Z.Z (gVert t) ∈ U)
    (hL : AnalyticAt ℂ Lchart (cartPoint a (b+t)-cartPoint a b))
    (hGrow : 0 < (Z.Z₁ (gVert t)*gVert t).im)
    (hCurve : ∀ᶠ t' in 𝓝 t, ContinuousAt gVert t' ∧ Z.Z (gVert t')=cartPoint a (b+t') ∧
      ∃ c > 0, HasDerivAt (fun v => Complex.normSq (gVert v)) c t') :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    let P := kernelPolynomial c₀
    let ω := scaledMellinWeight q τ d
    let w₀ := cartPoint a (b+t)
    let chart := fun z => Lchart (z-cartPoint a b)
    let ζ := fun l : ℂ => (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun z => weightLog d z
    let f := fun z => Complex.exp (Glog z)
    let Φ := fun z => phaseWithRoot a u h R lam eps z (curvedRoot a b χ z)
    let G := fun z => localG u h R lam eps z (rootSheet a u z (curvedRoot a b χ z))
    let ell := upperVerticalGConstant a u h R lam eps
    let Fplus := fun l => Matrix.diagonal (![Complex.exp (Glog (Z.Z l)/2),
      Complex.exp (-(Glog (Z.Z l)/2))]:Fin 2 → ℂ)
    let Fminus := fun l => Matrix.diagonal (![Complex.exp (-(Glog (Z.Z l)/2)),
      Complex.exp (Glog (Z.Z l)/2)]:Fin 2 → ℂ)
    let N := fun l => outerModel (szegoInfinity a b χ (deriv χ) (weightLog d))
      (curvedGamma a b χ (Z.Z l)) (szegoFunction a b χ (deriv χ) (weightLog d) (Z.Z l))
    let P₀ := fun l => N l*Fplus l*d7B0Inverse (ζ l) (ζ l).arg*
      physicalAiryMatrix (ζ l) .lowerRight*d7RightInverse (ζ l) (ζ l).arg*Fminus l
    let Cexit := fun l => d7ExitCoefficient (f (Z.Z l)) (Φ (Z.Z l)) (q:ℝ)
    let Y := physicalHomogeneousY c₀ a b χ q τ d
    let S := fun z : ℂ =>
      Matrix.replicateRow (Fin 1) (physicalYUSRow (physicalUpperDiskLensRegion (chart z))
        q ell (G z) (f z) (Φ z) (Y z 0) (Y z 1))
    PhysicalCutTubeClearance a δcut Kmax d ρ M_cut 128 (curvedCut b χ) →
    SzegoLocalTubeData a b M L η₀ C G₀ χ (deriv χ) (weightLog d) U V W →
    2/R = 1+eps*(Real.log u+1-(9/4-2*Real.log 2)) →
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) P ω) →
    let Hraw := fun z => S z*(d7ShiftExit (decide (z.re<a)) (P₀ (chart z)) (Cexit (chart z)))⁻¹
    ∃ r' > 0, ∃ H : ℂ → Matrix (Fin 1) (Fin 2) ℂ,
      ContinuousOn H (ball w₀ r') ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) (ball w₀ r')) ∧
      EqOn H Hraw (ball w₀ r' ∩ {z : ℂ | z.re≠a}) := by
  intro X eps d P ω w₀ chart ζ Glog f Φ G ell Fplus Fminus N P₀ Cexit Y S HT HS hR hClear hg Hraw
  let Cphys (z : ℂ) := d7ExitCoefficient (f z) (Φ z) (q:ℝ)
  let Urow (z : ℂ) := Matrix.replicateRow (Fin 1)
    (physicalYUSRow none q ell (G z) (f z) (Φ z) (Y z 0) (Y z 1))
  let Wraw (z : ℂ) := Urow z*(d7ShiftExit true (P₀ (chart z)) (Cphys z))⁻¹
  let Eraw (z : ℂ) := Urow z*(d7ShiftExit false (P₀ (chart z)) (Cphys z))⁻¹
  have hSeam : ∀ᶠ z in 𝓝 w₀, z.re=a →
      ∃ H : ℂ → Matrix (Fin 1) (Fin 2) ℂ, ContinuousAt H z ∧
        ∀ᶠ w in 𝓝 z, w.re≠a → H w=Hraw w :=
    physical_upper_vertical_actual_H_all_nearby_centers c₀ hq τ hX Z gVert
      hu hh ht hδ ha hb₂ hl₀ hRe hIm hVert hTube hL hGrow hCurve HS hR hClear hg
  obtain ⟨Rsmall,hRsmall,hSides⟩ := physical_upper_regular_H_strict_branches_analytic
    c₀ hq τ hX Z hu ht ha hb₂ hl₀ hRe hIm hVert hL hρ HT HS hClear hg
  obtain ⟨hCov,_⟩ :=
    physical_upper_inverse_covers_regular_lowerRight_neighborhood Z hl₀ hRe hIm hVert hL.continuousAt
  have hEq : ∀ᶠ z in 𝓝 w₀, (z.re<a → Hraw z=Wraw z) ∧ (a<z.re → Hraw z=Eraw z) := by
    filter_upwards [hCov] with z hz
    have hzRe : 0 < (chart z).re := hz.2.2.1
    have hzZ : Z.Z (chart z)=z := hz.2.2.2.2
    have hS : S z=Urow z := by
      change Matrix.replicateRow (Fin 1)
        (physicalYUSRow (physicalUpperDiskLensRegion (chart z)) q ell
          (G z) (f z) (Φ z) (Y z 0) (Y z 1))=Urow z
      rw [physicalUpperDiskLensRegion_eq_none_of_re_pos hzRe] <;> rfl
    have hC : Cexit (chart z)=Cphys z := by
      change d7ExitCoefficient (f (Z.Z (chart z))) (Φ (Z.Z (chart z))) (q:ℝ)=Cphys z
      rw [hzZ]
    constructor
    · intro hw
      change S z*(d7ShiftExit (decide (z.re<a)) (P₀ (chart z)) (Cexit (chart z)))⁻¹=Wraw z
      rw [hC,hS]
      simp only [hw,decide_true,Wraw]
    · intro he
      have hnot : ¬z.re<a := not_lt_of_gt he
      change S z*(d7ShiftExit (decide (z.re<a)) (P₀ (chart z)) (Cexit (chart z)))⁻¹=Eraw z
      rw [hC,hS]
      simp only [hnot,decide_false,Eraw]
  exact physical_upper_H_local_completion_analytic hRsmall
    (fun i j => (hSides i j).1) (fun i j => (hSides i j).2) hEq hSeam

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_vertical_actual_H_holomorphic_completion
