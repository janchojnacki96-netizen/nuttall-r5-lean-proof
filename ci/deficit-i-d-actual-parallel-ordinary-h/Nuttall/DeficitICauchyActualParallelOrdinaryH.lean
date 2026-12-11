import Nuttall.DeficitICauchyActualParallelNormalBanks
import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitIPhysicalUpperVerticalGSum

/-! The strict genuine parallel arm's two ordinary normal H limits,
with upper gauge and actual fixed labels. Its original-source
clearance and physical Mellin bounds are required at the very same
point, not inferred from the existence of a parallel operator. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology Matrix

set_option autoImplicit false

set_option maxHeartbeats 1700000 in
theorem PhysicalEndpointInverseCertificate.actual_parallel_upper_level_H_ordinary
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ c₁ C₁ stop s : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K) (tipUpper right : Bool)
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hSmall : 2*c₁≤C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hStop : 2 * (C₁ * ρ) ≤ stop) (hS : stop < S)
    (hF : AnalyticOnNhd ℂ L (Metric.ball (0:ℂ) R))
    {q p : ℕ} (hq : 0<q) (c : Fin p→ℂ) (t : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R₀ lam dTube δ Kmax M Xr Ls η B Gcap : ℝ} {χ : ℝ→ℝ}
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    {Tube Wdomain Guard : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr Ls η B Gcap χ (deriv χ) (weightLog dTube)
      Tube Wdomain Guard) :
    let bank := endpointLensUpper tipUpper right
    let Dρ := C₁*ρ
    let vv := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ bank
    let W := cauchyCurveArclengthParam
      (fun x => D.Z (lensTransition ρ c₁ C₁ bank x)) vv (2*Dρ) (Dρ/2) S
    let V := cauchyCurveArclengthTangent vv (2*Dρ) (Dρ/2) S
    let w := W s
    let σ : ℝ := if tipUpper then -1 else 1
    let Z (τ k : ℝ) := openedLipPhysicalNormal w (V s) (σ*τ) k
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R₀ lam ε
    let raw := d8ActualMellinLipRawRow q p a b u h R₀ lam d ε χ c ell
    let H (z : ℂ) := raw (endpointHorizontalStripRegion tipUpper (c₁*ρ) (L (z-A))) z
    s∈Ioo 0 (cauchyCurveArclength vv (2*Dρ) stop) →
    PhaseData a b u h R₀ lam ε →
    w∉range (physicalMomentPoint a b χ) →
    dTube=d → 128≤d*a → 128≤d*w.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    Tendsto (fun k => H (Z 1 k)) (𝓝[>] (0:ℝ))
      (𝓝 (raw (if right then some false else none) w)) ∧
    Tendsto (fun k => H (Z (-1) k)) (𝓝[>] (0:ℝ))
      (𝓝 (raw (if right then none else some true) w)) := by
  intro bank Dρ vv W V w σ Z ε d ell raw H hs DP hOff hScale hBase hClear hInt
  have hCut : w∉curvedCut b χ := by
    intro hw
    apply hOff
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hw
  have hC₀ (g : Option Bool) : ContinuousAt (raw g) w := by
    have hs₀ := actual_mellin_outer_lip_fixed_label_H_continuousAt
      hq c t hX (R:=R₀) ell (w₀:=w) g DP.u_pos DP.h_pos DP.b_pos hρ.le DP.a_eq DP.b_sq
      hDegree hχ hEnds hRight hCut hOff HT HS hScale hBase hClear hInt
    have hTo : Continuous (WithLp.toLp 2 : (Fin 2→ℂ) → D8Row) :=
      PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)
    exact hTo.continuousAt.comp hs₀
  have hZ (τ : ℝ) : Tendsto (Z τ) (𝓝[>] (0:ℝ)) (𝓝 w) :=
    openedLipPhysicalNormal_tendsto w (V s) (σ*τ)
  have hLim (τ : ℝ) (g : Option Bool)
      (hg : ∀ᶠ k in 𝓝[>] (0:ℝ),
        endpointHorizontalStripRegion tipUpper (c₁*ρ) (L (Z τ k-A))=g) :
      Tendsto (fun k => H (Z τ k)) (𝓝[>] (0:ℝ)) (𝓝 (raw g w)) := by
    refine ((hC₀ g).tendsto.comp (hZ τ)).congr' ?_
    filter_upwards [hg] with k hk
    change raw g (Z τ k) = raw (endpointHorizontalStripRegion tipUpper (c₁*ρ) (L (Z τ k-A))) (Z τ k)
    rw [hk]
  obtain ⟨hPlus,hMinus⟩ := D.actual_parallel_model_normal_signed_banks tipUpper right hρ hc hC
    hSmall hdlo hdhi hStop hS hF (s:=s) hs
  exact ⟨hLim 1 _ hPlus,hLim (-1) _ hMinus⟩

end Nuttall.DeficitI
