import Nuttall.DeficitIPhysicalUpperVerticalPDet
import Nuttall.DeficitIPhysicalUpperVerticalParametrixTraces
import Nuttall.DeficitIPhysicalUpperVerticalGaugedRowTraces
import Nuttall.DeficitIPhysicalUpperDiskLensExterior
import Nuttall.DeficitIPhysicalUpperExitPiecewiseHContinuity
import Nuttall.DeficitIPhysicalUpperWedgePhysicalPullback

/-! Actual H has a continuous completion across the open regular
upper vertical seam. The model wedge here is literally between the
true same-radius outgoing point and auxiliary positive axis. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set MeasureTheory TruncatedDeformation HomogeneousRow
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.SzegoInfinity Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LocalGDerivative Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix
noncomputable section

private def seamRow (x y : ℂ) : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.replicateRow (Fin 1) ![x,y]

private theorem seamRow_cont {f g : ℂ → ℂ} {w : ℂ}
    (hf : ContinuousAt f w) (hg : ContinuousAt g w) :
    ContinuousAt (fun z => seamRow (f z) (g z)) w := by
  change Tendsto (fun z => seamRow (f z) (g z)) (𝓝 w) (𝓝 (seamRow (f w) (g w)))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact hf
  · exact hg

private theorem seamRow_shear (x y v : ℂ) :
    seamRow x y*d7ExitShear v=seamRow x (y+x*v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [seamRow,d7ExitShear,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private def seamInside (g : ℝ → ℂ) (tL tR : ℝ) (l : ℂ) : Bool :=
  @decide (∃ t' ∈ Ioo tL tR,
    Complex.normSq (g t')=Complex.normSq l ∧ (g t').arg<l.arg ∧ l.arg<0) (Classical.propDecidable _)

set_option maxHeartbeats 1600000 in
theorem physical_upper_vertical_actual_H_local_both_presentations
    {n q : ℕ} (c₀ : Fin n → ℂ) (hq : 0 < q) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam t η δ M L η₀ C G₀ r s dlo dhi K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} {Lchart : ℂ → ℂ}
    (Z : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (gVert : ℝ → ℂ)
    (hu : 0 < u) (hh : 0 < h) (ht : 0 < t)
    (hη : 0 < η) (hδ : 0 < δ) (hHeight : b < b+t-η)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hl₀ : gVert t ∈ ball (0:ℂ) s) (hRe : 0 < (gVert t).re) (hIm : (gVert t).im < 0)
    (hVert : Z.Z (gVert t) = cartPoint a (b+t)) (hTube : Z.Z (gVert t) ∈ U)
    (hL : ContinuousAt Lchart (cartPoint a (b+t)-cartPoint a b))
    (hGrow : 0 < (Z.Z₁ (gVert t)*gVert t).im)
    (hActual : ∀ᶠ t' in 𝓝 t, ContinuousAt gVert t' ∧ (Z.Z (gVert t')).re=a ∧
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
    SzegoLocalTubeData a b M L η₀ C G₀ χ (deriv χ) (weightLog d) U V W →
    2/R = 1+eps*(Real.log u+1-(9/4-2*Real.log 2)) →
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) P ω) →
    ∃ tL tR : ℝ, t ∈ Ioo tL tR ∧
      ∃ H : ℂ → Matrix (Fin 1) (Fin 2) ℂ, ContinuousAt H w₀ ∧
        ∀ᶠ z in 𝓝 w₀, z.re ≠ a →
          let l := chart z
          let inside := seamInside gVert tL tR l
          H z = S z*(d7ShiftExit inside (P₀ l) (Cexit l))⁻¹ ∧
          H z = S z*(d7ShiftExit (decide (z.re<a)) (P₀ l) (Cexit l))⁻¹ := by
  classical
  intro X eps d P ω w₀ chart ζ Glog f Φ G ell Fplus Fminus N P₀ Cexit Y S D hR hClear hg
  let l₀ := gVert t
  let g := fun z => (q:ℂ)*(G z-ell/2)
  let U₁ := fun z => Y z 0*Complex.exp (-g z)
  let U₂ := fun z => Y z 1*Complex.exp (g z)
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqC : ((q:ℝ):ℂ)=(q:ℂ) := by norm_cast
  have hB : l₀ ∈ closedBall (0:ℂ) s := ball_subset_closedBall hl₀
  have hChart0 : chart w₀=l₀ := by
    have E := (Z.right l₀ hB).2
    rw [hVert] at E
    exact E
  obtain ⟨_,hChart⟩ :=
    physical_upper_inverse_covers_regular_lowerRight_neighborhood Z hl₀ hRe hIm hVert hL
  obtain ⟨tL,tR,ht',hWedge⟩ :=
    physical_upper_true_wedge_pullback_eq_west Z hl₀ hRe hIm hVert hL hGrow hActual
  obtain ⟨hU₁,Up,Um,hUp,hUm,hEqp,hEqm,hDiff⟩ :=
    physical_upper_vertical_gauged_row_extensions c₀ hq τ hX hu hh D.graph.height_pos ht
      hη hδ hHeight ha hb₂ D.graph.graph_cont D.graph.left_end D.graph.right_end
      (fun y hy => (D.graph.graph_value y hy).1) hR hClear hg
  obtain ⟨hPm,hCm,-⟩ :=
    physical_upper_vertical_P_neighborhood_data D Z hu ht hqR hB hRe hIm hVert hTube
  have hP : ContinuousAt (fun z => P₀ (chart z)) w₀ := by
    have hPc : Tendsto P₀ (𝓝 l₀) (𝓝 (P₀ l₀)) := hPm
    change Tendsto (fun z => P₀ (chart z)) (𝓝 w₀) (𝓝 (P₀ (chart w₀)))
    rw [hChart0]
    exact hPc.comp hChart
  have hC : ContinuousAt (fun z => Cexit (chart z)) w₀ := by
    have hCc : Tendsto Cexit (𝓝 l₀) (𝓝 (Cexit l₀)) := hCm
    change Tendsto (fun z => Cexit (chart z)) (𝓝 w₀) (𝓝 (Cexit (chart w₀)))
    rw [hChart0]
    exact hCc.comp hChart
  have hζ : ζ l₀ ≠ 0 := by
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hqR _).ne')
    intro H
    change 0 < l₀.re at hRe
    rw [H,Complex.zero_re] at hRe
    exact lt_irrefl _ hRe
  have hDet : (P₀ (chart w₀)).det ≠ 0 := by
    rw [hChart0]
    exact physical_upper_vertical_unshifted_P_det_ne_zero hζ
  have hCC : Up w₀=Um w₀+U₁ w₀*Cexit (chart w₀) := by
    rw [hChart0]
    change Up w₀=Um w₀+U₁ w₀*d7ExitCoefficient (f (Z.Z l₀)) (Φ (Z.Z l₀)) (q:ℝ)
    rw [show Z.Z l₀=w₀ from hVert]
    change Up w₀=Um w₀+U₁ w₀*(Complex.exp (weightLog d w₀)*
      Complex.exp (((q:ℝ):ℂ)*Φ w₀))
    rw [hqC]
    exact hDiff
  let Sp := fun z => seamRow (U₁ z) (Up z)
  let Sm := fun z => seamRow (U₁ z) (Um z)
  have hJump : Sp w₀=Sm w₀*d7ExitShear (Cexit (chart w₀)) := by
    change seamRow (U₁ w₀) (Up w₀) =
      seamRow (U₁ w₀) (Um w₀)*d7ExitShear (Cexit (chart w₀))
    rw [seamRow_shear,hCC]
  let West := {z : ℂ | z.re<a}
  let H := West.piecewise
    (fun z => Sp z*(P₀ (chart z)*d7ExitShear (Cexit (chart z)))⁻¹)
    (fun z => Sm z*(P₀ (chart z))⁻¹)
  have hcH : ContinuousAt H w₀ :=
    physical_upper_exit_piecewise_H_continuousAt West (seamRow_cont hU₁ hUp)
      (seamRow_cont hU₁ hUm) hP hC hDet hJump
  have hEqp' : ∀ᶠ z in 𝓝 w₀, z.re<a → U₂ z=Up z :=
    eventually_inf_principal.mp hEqp
  have hEqm' : ∀ᶠ z in 𝓝 w₀, a<z.re → U₂ z=Um z :=
    eventually_inf_principal.mp hEqm
  refine ⟨tL,tR,ht',H,hcH,?_⟩
  filter_upwards [hWedge,hEqp',hEqm'] with z hz hp hm
  intro hne
  have hS : S z=seamRow (U₁ z) (U₂ z) := by
    have hExt := physicalUpperDiskLensRegion_eq_none_of_re_pos hz.1
    change Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalUpperDiskLensRegion (chart z)) q ell
        (G z) (f z) (Φ z) (Y z 0) (Y z 1))=_
    rw [hExt]
    apply congrArg (Matrix.replicateRow (Fin 1))
    obtain ⟨h₁,h₂⟩ := physicalYUSRow_entries none q ell (G z) (f z) (Φ z) (Y z 0) (Y z 1)
    funext i
    fin_cases i
    · simpa [U₁,g,physicalSLensCoefficient] using h₁
    · simpa [U₂,g] using h₂
  have hw := hz.2.2.2
  change H z = S z*(d7ShiftExit (seamInside gVert tL tR (chart z))
    (P₀ (chart z)) (Cexit (chart z)))⁻¹ ∧
    H z = S z*(d7ShiftExit (decide (z.re<a)) (P₀ (chart z)) (Cexit (chart z)))⁻¹
  by_cases hWest : z.re<a
  · have hInside : ∃ t' ∈ Ioo tL tR, Complex.normSq (gVert t')=Complex.normSq (chart z) ∧
        (gVert t').arg<(chart z).arg ∧ (chart z).arg<0 := hw.mpr hWest
    have hBool : seamInside gVert tL tR (chart z)=true := by
      simp only [seamInside,hInside,decide_true]
    rw [hBool]
    constructor <;> simp [H,West,Set.piecewise,hWest,hS,Sp,hp hWest,d7ShiftExit]
  · have hEast : a<z.re := lt_of_le_of_ne (le_of_not_gt hWest) (Ne.symm hne)
    have hOutside : ¬∃ t' ∈ Ioo tL tR, Complex.normSq (gVert t')=Complex.normSq (chart z) ∧
        (gVert t').arg<(chart z).arg ∧ (chart z).arg<0 := (not_congr hw).mpr hWest
    have hBool : seamInside gVert tL tR (chart z)=false := by
      simp only [seamInside,hOutside,decide_false]
    rw [hBool]
    constructor <;> simp [H,West,Set.piecewise,hWest,hS,Sm,hm hEast,d7ShiftExit]

set_option maxHeartbeats 1600000 in
theorem physical_upper_vertical_actual_H_continuous_completion
    {n q : ℕ} (c₀ : Fin n → ℂ) (hq : 0 < q) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam t η δ M L η₀ C G₀ r s dlo dhi K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} {Lchart : ℂ → ℂ}
    (Z : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (gVert : ℝ → ℂ)
    (hu : 0 < u) (hh : 0 < h) (ht : 0 < t)
    (hη : 0 < η) (hδ : 0 < δ) (hHeight : b < b+t-η)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hl₀ : gVert t ∈ ball (0:ℂ) s) (hRe : 0 < (gVert t).re) (hIm : (gVert t).im < 0)
    (hVert : Z.Z (gVert t) = cartPoint a (b+t)) (hTube : Z.Z (gVert t) ∈ U)
    (hL : ContinuousAt Lchart (cartPoint a (b+t)-cartPoint a b))
    (hGrow : 0 < (Z.Z₁ (gVert t)*gVert t).im)
    (hActual : ∀ᶠ t' in 𝓝 t, ContinuousAt gVert t' ∧ (Z.Z (gVert t')).re=a ∧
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
    SzegoLocalTubeData a b M L η₀ C G₀ χ (deriv χ) (weightLog d) U V W →
    2/R = 1+eps*(Real.log u+1-(9/4-2*Real.log 2)) →
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) P ω) →
    ∃ tL tR : ℝ, t ∈ Ioo tL tR ∧
      ∃ H : ℂ → Matrix (Fin 1) (Fin 2) ℂ, ContinuousAt H w₀ ∧
        ∀ᶠ z in 𝓝 w₀, z.re ≠ a →
          let l := chart z
          let inside := seamInside gVert tL tR l
          H z = S z*(d7ShiftExit inside (P₀ l) (Cexit l))⁻¹ := by
  intro X eps d P ω w₀ chart ζ Glog f Φ G ell Fplus Fminus N P₀ Cexit Y S D hR hClear hg
  obtain ⟨tL,tR,ht',H,hH,hEq⟩ :=
    physical_upper_vertical_actual_H_local_both_presentations c₀ hq τ hX Z
      (gVert := gVert) hu hh ht hη hδ hHeight
      ha hb₂ hl₀ hRe hIm hVert hTube hL hGrow hActual D hR hClear hg
  exact ⟨tL,tR,ht',H,hH,hEq.mono (fun _ hz hne => (hz hne).1)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_vertical_actual_H_continuous_completion
#print axioms Nuttall.DeficitI.physical_upper_vertical_actual_H_local_both_presentations
