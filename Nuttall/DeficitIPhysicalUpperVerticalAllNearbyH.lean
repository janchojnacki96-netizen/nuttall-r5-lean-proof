import Nuttall.DeficitIPhysicalUpperVerticalActualHNeighborhood
import Nuttall.DeficitIPhysicalUpperNearbyCenterInputs

/-! Every nearby axis point has an ordinary extension of the
same actual off-axis S P⁻¹. Changing the regular seam center does not
change any physical functions or the fixed west-side shift rule. -/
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

set_option maxHeartbeats 1600000 in
theorem physical_upper_vertical_actual_H_all_nearby_centers
    {n q : ℕ} (c₀ : Fin n → ℂ) (hq : 0 < q) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam t δ M L η₀ C G₀ r s dlo dhi K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} {Lchart : ℂ → ℂ}
    (Z : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (gVert : ℝ → ℂ)
    (hu : 0 < u) (hh : 0 < h) (ht : 0 < t)
    (hδ : 0 < δ)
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
    SzegoLocalTubeData a b M L η₀ C G₀ χ (deriv χ) (weightLog d) U V W →
    2/R = 1+eps*(Real.log u+1-(9/4-2*Real.log 2)) →
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) P ω) →
    let Hraw := fun z => S z*(d7ShiftExit (decide (z.re<a)) (P₀ (chart z)) (Cexit (chart z)))⁻¹
    ∀ᶠ z in 𝓝 w₀, z.re=a →
      ∃ H : ℂ → Matrix (Fin 1) (Fin 2) ℂ, ContinuousAt H z ∧
        ∀ᶠ z' in 𝓝 z, z'.re≠a → H z'=Hraw z' := by
  intro X eps d P ω w₀ chart ζ Glog f Φ G ell Fplus Fminus N P₀ Cexit Y S D hR hClear hg Hraw
  have hHeights := physical_upper_regular_nearby_center_inputs D.tube_open Z ht hl₀ hRe hIm
    hTube hL hGrow hCurve
  let height := fun z : ℂ => z.im-b
  have hh₀ : height w₀=t := by
    change (cartPoint a (b+t)).im-b=t
    rw [cartPoint_im]
    ring
  have hH : ContinuousAt height w₀ := Complex.continuous_im.continuousAt.sub continuousAt_const
  have hT : Tendsto height (𝓝 w₀) (𝓝 t) := by
    rw [← hh₀]
    exact hH
  have hNear := hT.eventually hHeights
  filter_upwards [hNear] with z hz
  intro hzRe
  let t' := height z
  obtain ⟨ht',hl',hRe',hIm',hVert',hTube',hL',hGrow',hActual'⟩ := hz
  have hCenter : cartPoint a (b+t')=z := by
    apply Complex.ext
    · simpa only [cartPoint_re] using hzRe.symm
    · rw [cartPoint_im]
      unfold t' height
      ring
  have hη' : 0<t'/2 := half_pos ht'
  have hHeight' : b<b+t'-t'/2 := by linarith
  obtain ⟨tL,tR,htMid,H,hH₀,hEq⟩ :=
    physical_upper_vertical_actual_H_local_both_presentations c₀ hq τ hX Z gVert
      hu hh ht' hη' hδ hHeight' ha hb₂ hl' hRe' hIm' hVert' hTube' hL'.continuousAt
      hGrow' hActual' D hR hClear hg
  refine ⟨H,?_,?_⟩
  · rw [← hCenter]
    exact hH₀
  · rw [← hCenter]
    exact hEq.mono (fun w hw hne => (hw hne).2)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_vertical_actual_H_all_nearby_centers
