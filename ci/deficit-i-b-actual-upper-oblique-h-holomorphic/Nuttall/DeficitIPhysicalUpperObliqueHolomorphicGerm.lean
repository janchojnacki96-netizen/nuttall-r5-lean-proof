import Nuttall.DeficitIPhysicalUpperObliqueHOrdinary
import Nuttall.DeficitIObliqueAnalyticGerm
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Filter Metric Set MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot CurvedQuarterRoot LowerEndpointGraph PhysicalPhaseAdapter
open OuterLog OuterModel PhysicalCutClearance
open SzegoLocalTubeBound SzegoRegularizedTrace SzegoInfinity SzegoPhysicalTube
open Airy Airy.Saddle
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2800000 in
theorem physical_upper_oblique_actual_H_holomorphic_germ
    {n q : ℕ} (c₀ : Fin n → ℂ)
    {a b u h R lam eps τ Xr δ Kmax d ρ M L η B G₀ r s dlo dhi K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} {A : ℂ} {Lchart : ℂ → ℂ}
    (hq : 0 < q) (hu : 0 < u) (hd : 0 < d) (hρ : 0 ≤ ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G₀ χ (deriv χ) (weightLog d) U V W)
    (Z : PhysicalEndpointInverseCertificate A Lchart r s dlo dhi K)
    {l₀ : ℂ} (hl₀ : l₀ ∈ ball (0:ℂ) s) (hSlit : l₀ ∈ slitPlane)
    (hK : Z.Z l₀ ∉ curvedCut b χ)
    (hOff : Z.Z l₀ ∉ range (physicalMomentPoint a b χ))
    (hIm : (Z.Z l₀).im ≠ 0) (hClear : 128 < d*(Z.Z l₀).re)
    (hg : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d))) (upper : Bool) (ell : ℂ)
    (hθ : l₀.arg = (if upper then 2*Real.pi/3 else -(2*Real.pi/3))) :
    let ray := if upper then Ray.upperOblique else Ray.lowerOblique
    let ζ := fun l : ℂ => (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun l => weightLog d (Z.Z l)
    let t := fun l => Complex.exp (Glog l/2)
    let f := fun l => Complex.exp (Glog l)
    let N := fun l => outerModel (szegoInfinity a b χ (deriv χ) (weightLog d))
      (curvedGamma a b χ (Z.Z l)) (szegoFunction a b χ (deriv χ) (weightLog d) (Z.Z l))
    let P := fun (side : Bool) l =>
      N l * d7Weight (t l) * d7B0Inverse (ζ l) (ζ l).arg *
      physicalAiryMatrix (ζ l) (if side then ray.plusSide else ray.minusSide) *
      d7RightInverse (ζ l) (ζ l).arg * d7WeightInverse (t l)
    let G := fun l => localG u h R lam eps (Z.Z l)
      (rootSheet a u (Z.Z l) (curvedRoot a b χ (Z.Z l)))
    let φ := fun l => phaseWithRoot a u h R lam eps (Z.Z l) (curvedRoot a b χ (Z.Z l))
    let Y := fun l => physicalHomogeneousY c₀ a b χ q τ d (Z.Z l)
    let S := fun side l => Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalUpperObliqueRegion upper side) q ell (G l) (f l) (φ l) (Y l 0) (Y l 1))
    let Sraw := fun l => Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalUpperDiskLensRegion l) q ell (G l) (f l) (φ l) (Y l 0) (Y l 1))
    (∀ l ∈ closedBall (0:ℂ) s ∩ slitPlane,
      φ l = -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l)) →
    ∃ H : ℂ → Matrix (Fin 1) (Fin 2) ℂ,
      (∀ i j, AnalyticAt ℂ (fun l => H l i j) l₀) ∧
      ∀ᶠ l in 𝓝 l₀, ∀ side : Bool, physicalUpperObliqueOpenSide upper side l →
        H l = Sraw l*(P side l)⁻¹ := by
  intro ray ζ Glog t f N P G φ Y S Sraw hphase
  let Hplus := fun l => S true l*(P true l)⁻¹
  let Hminus := fun l => S false l*(P false l)⁻¹
  have hc : l₀ ∈ closedBall (0:ℂ) s := ball_subset_closedBall hl₀
  have hZ : ContinuousAt Z.Z l₀ := (Z.analytic l₀ hc).continuousAt
  have hPoint : φ l₀ = -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l₀) :=
    hphase l₀ ⟨hc,hSlit⟩
  have h0 := physical_upper_oblique_actual_H_analytic_branches c₀
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (eps:=eps) (τ:=τ)
    hq hu hd hρ HT HS Z hc hSlit hK hOff hIm hClear hg upper ell hθ hPoint
  let R₀ := fun v : ℝ => (1+(v:ℂ))*l₀
  have hR₀ : Continuous R₀ :=
    (continuous_const.add Complex.continuous_ofReal).mul continuous_const
  have h0R : R₀ 0 = l₀ := by simp [R₀]
  have hRT : Tendsto R₀ (𝓝 (0:ℝ)) (𝓝 l₀) := by rw [← h0R]; exact hR₀.tendsto _
  have hBall : ∀ᶠ l in 𝓝 l₀, l ∈ closedBall (0:ℂ) s :=
    mem_of_superset (isOpen_ball.mem_nhds hl₀) ball_subset_closedBall
  have hSlt : ∀ᶠ l in 𝓝 l₀, l ∈ slitPlane := isOpen_slitPlane.mem_nhds hSlit
  have hCut : ∀ᶠ l in 𝓝 l₀, Z.Z l ∉ curvedCut b χ :=
    hZ.eventually ((curvedCut_closed HS.graph.graph_cont).isOpen_compl.mem_nhds hK)
  have hClosed := physicalMomentPoint_isClosed_range HS.graph.graph_cont
    (show χ (-b)=a ∧ χ b=a from ⟨HS.graph.left_end,HS.graph.right_end⟩)
  have hSrc : ∀ᶠ l in 𝓝 l₀, Z.Z l ∉ range (physicalMomentPoint a b χ) :=
    hZ.eventually (hClosed.isOpen_compl.mem_nhds hOff)
  have hNZ : ∀ᶠ l in 𝓝 l₀, (Z.Z l).im ≠ 0 := by
    have ht : Tendsto (fun l => (Z.Z l).im) (𝓝 l₀) (𝓝 (Z.Z l₀).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hZ
    exact ht.eventually (isClosed_singleton.isOpen_compl.mem_nhds hIm)
  have hCl : ∀ᶠ l in 𝓝 l₀, 128 < d*(Z.Z l).re := by
    have ht : ContinuousAt (fun l => d*(Z.Z l).re) l₀ :=
      continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hZ)
    exact ht.eventually (Ioi_mem_nhds hClear)
  have hRad : ∀ᶠ v in 𝓝 (0:ℝ), Hplus (R₀ v) = Hminus (R₀ v) := by
    have hSt : ∀ᶠ v in 𝓝 (0:ℝ), -1 < v := Ioi_mem_nhds (by norm_num)
    filter_upwards [hRT.eventually hBall,hRT.eventually hSlt,hRT.eventually hCut,
      hRT.eventually hSrc,hRT.eventually hNZ,hRT.eventually hCl,hSt]
      with v hv₀ hvSl hvK hvO hvI hvCl hvneg
    have hvarg : (R₀ v).arg = (if upper then 2*Real.pi/3 else -(2*Real.pi/3)) := by
      have H : R₀ v = (((1+v:ℝ)):ℂ)*l₀ := by simp [R₀]
      rw [H,Complex.arg_real_mul l₀ (by linarith only [hvneg]),hθ]
    have H := physical_upper_oblique_actual_H_continuousAt c₀
      (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (eps:=eps) (τ:=τ)
      hq hu hd hρ HT HS Z hv₀ hvSl hvK hvO hvI hvCl hg upper ell hvarg
      (hphase _ ⟨hv₀,hvSl⟩)
    exact H.2.1
  have hE (i : Fin 1) (j : Fin 2) : (fun l => Hplus l i j) =ᶠ[𝓝 l₀] (fun l => Hminus l i j) := by
    apply oblique_analytic_germs_eq_of_radial_agreement (Complex.slitPlane_ne_zero hSlit)
      (h0.1 true i j) (h0.1 false i j)
    filter_upwards [hRad] with v hv
    exact congrArg (fun M : Matrix (Fin 1) (Fin 2) ℂ => M i j) hv
  have hE' : Hplus =ᶠ[𝓝 l₀] Hminus := by
    have l00 := hE 0 0
    have l01 := hE 0 1
    filter_upwards [l00,l01] with l hl0 hl1
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact hl0
    · exact hl1
  refine ⟨Hminus,h0.1 false,?_⟩
  have hRaw : ∀ᶠ l in 𝓝 l₀, ∀ side : Bool, physicalUpperObliqueOpenSide upper side l →
      Sraw l*(P side l)⁻¹ = S side l*(P side l)⁻¹ := h0.2.2
  filter_upwards [hE',hRaw] with l he hraw
  intro side hside
  cases side
  · exact (hraw false hside).symm
  · exact he.symm.trans (hraw true hside).symm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_oblique_actual_H_holomorphic_germ
