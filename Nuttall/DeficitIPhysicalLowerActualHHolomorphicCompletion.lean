import Nuttall.DeficitIPhysicalUpperActualHHolomorphicCompletion
import Nuttall.DeficitIPhysicalLowerHReflectionTransport

namespace Nuttall.DeficitI
open Complex Filter Metric Set MeasureTheory TruncatedDeformation HomogeneousRow
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.SzegoInfinity Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LocalGDerivative Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 2800000 in
theorem physical_lower_vertical_actual_H_holomorphic_completion
    {n q : ℕ} (c₀ : Fin n → ℂ) (hq : 0 < q) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam t δ M L η₀ C G₀ r s dlo dhi K δcut Kmax ρ M_cut : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} {Lchart : ℂ → ℂ}
    (Z : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (gVert : ℝ → ℂ)
    (hχEven : ∀ y ∈ Ioo (-b) b, χ (-y) = χ y)
    (p : ℤ) (hqLam : (q:ℝ)*lam = (p:ℝ))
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
    let P := kernelPolynomial (fun j => conj (c₀ j))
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
    let Ll := fun x : ℂ => conj (Lchart (conj x))
    let SL := fun z : ℂ =>
      Matrix.replicateRow (Fin 1) (physicalYUSRow
        (physicalLowerDiskLensRegion (Ll (z-cartPoint a (-b))))
        q ell (G z) (f z) (Φ z) (Y z 0) (Y z 1))
    let z₀ := cartPoint a (-b-t)
    PhysicalCutTubeClearance a δcut Kmax d ρ M_cut 128 (curvedCut b χ) →
    SzegoLocalTubeData a b M L η₀ C G₀ χ (deriv χ) (weightLog d) U V W →
    2/R = 1+eps*(Real.log u+1-(9/4-2*Real.log 2)) →
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) P ω) →
    let Hraw := fun z => SL z *
      (physicalLowerRegularExitP a (fun w => P₀ (chart w))
        (fun w => d7ExitCoefficient (f w) (Φ w) (q:ℝ)) z)⁻¹
    ∃ r' > 0, ∃ H : ℂ → Matrix (Fin 1) (Fin 2) ℂ,
      ContinuousOn H (ball z₀ r') ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) (ball z₀ r')) ∧
      EqOn H Hraw (ball z₀ r' ∩ {z : ℂ | z.re≠a}) := by
  intro X eps d P ω w₀ chart ζ Glog f Φ G ell Fplus Fminus N P₀ Cexit Y Ll SL z₀ HT HS hR hClear hg Hraw
  let c := fun j : Fin n => conj (c₀ j)
  let Pactual := fun w => P₀ (chart w)
  let Cphys := fun w => d7ExitCoefficient (f w) (Φ w) (q:ℝ)
  let YU := physicalHomogeneousY c a b χ q τ d
  let Urow := fun w => Matrix.replicateRow (Fin 1)
    (physicalYUSRow none q ell (G w) (f w) (Φ w) (YU w 0) (YU w 1))
  let Uraw := fun w => Urow w * (d7ShiftExit (decide (w.re<a)) (Pactual w) (Cphys w))⁻¹
  let SU := fun w => Matrix.replicateRow (Fin 1)
    (physicalYUSRow (physicalUpperDiskLensRegion (chart w)) q ell
      (G w) (f w) (Φ w) (YU w 0) (YU w 1))
  let UrawLens := fun w => SU w *
    (d7ShiftExit (decide (w.re<a)) (Pactual w) (Cexit (chart w)))⁻¹
  obtain ⟨ρU,hρU,HU,hcont,hana,hagree⟩ :=
    physical_upper_vertical_actual_H_holomorphic_completion c hq τ hX Z gVert
      hu hh ht hδ hρ ha hb₂ hl₀ hRe hIm hVert hTube hL hGrow hCurve HT HS hR hClear hg
  obtain ⟨hCov,_⟩ :=
    physical_upper_inverse_covers_regular_lowerRight_neighborhood Z hl₀ hRe hIm hVert hL.continuousAt
  have hEq : ∀ᶠ w in 𝓝 w₀, UrawLens w = Uraw w := by
    filter_upwards [hCov] with w hw
    have hRight : 0 < (chart w).re := hw.2.2.1
    have hzZ : Z.Z (chart w) = w := hw.2.2.2.2
    have hS : SU w = Urow w := by
      dsimp only [SU,Urow]
      rw [physicalUpperDiskLensRegion_eq_none_of_re_pos hRight]
    have hC : Cexit (chart w) = Cphys w := by
      dsimp only [Cexit,Cphys]
      rw [hzZ]
    dsimp only [UrawLens,Uraw]
    rw [hS,hC]
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hscl : ((((q:ℝ)^(2/3:ℝ):ℝ):ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hqR _).ne'
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hqR)
    (inv_pos.mpr (mellinW_spec hq hX).1)
  have hdet : ∀ᶠ w in 𝓝 w₀, (Pactual w).det ≠ 0 := by
    filter_upwards [hCov] with w hw
    have hRight : 0 < (chart w).re := hw.2.2.1
    have hc : chart w ≠ 0 := by
      intro H
      rw [H,Complex.zero_re] at hRight
      exact (lt_irrefl _) hRight
    have hz : ζ (chart w) ≠ 0 := mul_ne_zero hscl hc
    exact physical_upper_vertical_unshifted_P_det_ne_zero
      (a:=a) (b:=b) (d:=d) (χ:=χ) (χ':=deriv χ) (w:=Z.Z (chart w)) hz
  obtain ⟨η,hη,hEqBall⟩ := Metric.eventually_nhds_iff_ball.mp hEq
  let σU := min ρU η
  have hσU : 0 < σU := lt_min hρU hη
  have hSub : ball w₀ σU ⊆ ball w₀ ρU := ball_subset_ball (min_le_left _ _)
  have hUC : ∃ ρ > 0, ∃ F : ℂ → Matrix (Fin 1) (Fin 2) ℂ,
      ContinuousOn F (ball w₀ ρ) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z => F z i j) (ball w₀ ρ)) ∧
      EqOn F Uraw (ball w₀ ρ ∩ {z : ℂ | z.re≠a}) := by
    refine ⟨σU,hσU,HU,hcont.mono hSub,fun i j => (hana i j).mono hSub,?_⟩
    intro z hz
    have H : HU z = UrawLens z := hagree ⟨hSub hz.1,hz.2⟩
    exact H.trans (hEqBall z (ball_subset_ball (min_le_right _ _) hz.1))
  let xu := w₀-cartPoint a b
  let xl := z₀-cartPoint a (-b)
  have hc : conj xl = xu := by
    dsimp only [xl,xu,z₀,w₀]
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,cartPoint_re,cartPoint_im] <;> ring
  have hLc : ContinuousAt Lchart (conj xl) := by rw [hc]; exact hL.continuousAt
  have hLC : ContinuousAt (Lchart ∘ (conj : ℂ → ℂ)) xl :=
    hLc.comp Complex.continuous_conj.continuousAt
  have hLL : ContinuousAt Ll xl := Complex.continuous_conj.continuousAt.comp hLC
  have hLlr : 0 < (Ll xl).re := by
    have H := (Z.right (gVert t) (ball_subset_closedBall hl₀)).2
    rw [hVert] at H
    change Lchart xu = gVert t at H
    dsimp only [Ll]
    rw [hc,Complex.conj_re,H]
    exact hRe
  have hdiff (x : ℝ) (hx : x ∈ Ioo (-b) b) : DifferentiableAt ℝ χ x :=
    (HS.graph.graph_deriv x hx).differentiableAt
  exact physical_lower_regular_H_of_upper_exterior_completion c₀ Pactual hu
    HS.graph.height_pos ht hχEven hdiff hd hClear p hqLam hLL hLlr hdet hUC

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_lower_vertical_actual_H_holomorphic_completion
