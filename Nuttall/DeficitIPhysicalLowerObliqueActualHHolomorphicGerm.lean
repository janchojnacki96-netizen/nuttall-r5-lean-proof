import Nuttall.DeficitIPhysicalUpperObliqueHolomorphicGerm
import Nuttall.DeficitIPhysicalLowerObliqueHolomorphicGerm
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Filter Metric Set MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot CurvedQuarterRoot LowerEndpointGraph PhysicalPhaseAdapter
open OuterLog OuterModel PhysicalCutClearance
open SzegoLocalTubeBound SzegoRegularizedTrace SzegoInfinity SzegoPhysicalTube
open Airy Airy.Saddle
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 3000000 in
theorem physical_lower_oblique_actual_H_holomorphic_germ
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
    (hEven : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hg : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial (fun j => conj (c₀ j)))
      (scaledMellinWeight q τ d))) (upper : Bool) (p : ℤ) (hqLam : (q:ℝ)*lam = (p:ℝ))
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
    let Zl := fun l : ℂ => conj (Z.Z (conj l))
    let G := fun w => localG u h R lam eps w (rootSheet a u w (curvedRoot a b χ w))
    let φ := fun w => phaseWithRoot a u h R lam eps w (curvedRoot a b χ w)
    let f := fun w => Complex.exp (weightLog d w)
    let ell := upperVerticalGConstant a u h R lam eps
    let YL := physicalHomogeneousY c₀ a b χ q τ d
    let Sl := fun l => Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalLowerDiskLensRegion l) q ell (G (Zl l)) (f (Zl l))
        (φ (Zl l)) (YL (Zl l) 0) (YL (Zl l) 1))
    let Pl := fun side l => d7Reflection false (P side (conj l))
    (∀ l ∈ closedBall (0:ℂ) s ∩ slitPlane,
      φ (Z.Z l) = -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l)) →
    ∃ H : ℂ → Matrix (Fin 1) (Fin 2) ℂ,
      (∀ i j, AnalyticAt ℂ (fun l => H l i j) (conj l₀)) ∧
      ∀ᶠ l in 𝓝 (conj l₀), ∀ side : Bool,
        physicalUpperObliqueOpenSide upper side (conj l) → H l = Sl l*(Pl side l)⁻¹ := by
  intro ray ζ Glog t fA N P Zl G φ f ell YL Sl Pl hphase
  let c := fun j : Fin n => conj (c₀ j)
  have hUpper := physical_upper_oblique_actual_H_holomorphic_germ c
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (eps:=eps) (τ:=τ)
    hq hu hd hρ HT HS Z hl₀ hSlit hK hOff hIm hClear hg upper ell hθ hphase
  have hc : l₀ ∈ closedBall (0:ℂ) s := ball_subset_closedBall hl₀
  have hZ : ContinuousAt Z.Z l₀ := (Z.analytic l₀ hc).continuousAt
  have hCut : ∀ᶠ l in 𝓝 l₀, Z.Z l ∉ curvedCut b χ :=
    hZ.eventually ((curvedCut_closed HS.graph.graph_cont).isOpen_compl.mem_nhds hK)
  have hNZ : ∀ᶠ l in 𝓝 l₀, (Z.Z l).im ≠ 0 := by
    have ht : Tendsto (fun l => (Z.Z l).im) (𝓝 l₀) (𝓝 (Z.Z l₀).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hZ
    exact ht.eventually (isClosed_singleton.isOpen_compl.mem_nhds hIm)
  have hCl : ∀ᶠ l in 𝓝 l₀, 128 < d*(Z.Z l).re := by
    have ht : ContinuousAt (fun l => d*(Z.Z l).re) l₀ :=
      continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hZ)
    exact ht.eventually (Ioi_mem_nhds hClear)
  have hGuard : ∀ᶠ l in 𝓝 l₀, Z.Z l ∉ curvedCut b χ ∧ (Z.Z l).im ≠ 0 ∧ 128 ≤ d*(Z.Z l).re := by
    filter_upwards [hCut,hNZ,hCl] with l hkl hil hcl
    change 128 < d*(Z.Z l).re at hcl
    exact ⟨hkl,hil,hcl.le⟩
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hscl : ((((q:ℝ)^(2/3:ℝ):ℝ):ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hqR _).ne'
  have hdet : ∀ᶠ l in 𝓝 l₀, ∀ side : Bool, (P side l).det ≠ 0 := by
    have hNZmodel : ∀ᶠ l in 𝓝 l₀, l ≠ 0 :=
      isClosed_singleton.isOpen_compl.mem_nhds (Complex.slitPlane_ne_zero hSlit)
    filter_upwards [hNZmodel] with l hl
    change l ≠ 0 at hl
    intro side
    let Pb := N l * d7Weight (t l) * d7B0Inverse (ζ l) (ζ l).arg *
      physicalAiryMatrix (ζ l) .lowerRight * d7RightInverse (ζ l) (ζ l).arg *
      d7WeightInverse (t l)
    have heq : (P side l).det = Pb.det := by
      simp only [P,Pb,Matrix.det_mul,physicalAiryMatrix_det,mul_one]
    rw [heq]
    have hz : ζ l ≠ 0 := mul_ne_zero hscl hl
    have hW₁ : d7Weight (t l) = Matrix.diagonal
        (![Complex.exp (Glog l/2), Complex.exp (-(Glog l/2))] : Fin 2 → ℂ) := by
      dsimp only [t]
      rw [Complex.exp_neg]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    have hW₂ : d7WeightInverse (t l) = Matrix.diagonal
        (![Complex.exp (-(Glog l/2)), Complex.exp (Glog l/2)] : Fin 2 → ℂ) := by
      dsimp only [t]
      rw [Complex.exp_neg]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    dsimp only [Pb]
    rw [hW₁,hW₂]
    exact physical_upper_vertical_unshifted_P_det_ne_zero
      (a:=a) (b:=b) (d:=d) (χ:=χ) (χ':=deriv χ) (w:=Z.Z l) hz
  have hDiff (x : ℝ) (hx : x ∈ Ioo (-b) b) : DifferentiableAt ℝ χ x :=
    (HS.graph.graph_deriv x hx).differentiableAt
  exact physical_lower_oblique_H_holomorphic_germ_of_upper
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (eps:=eps) (τ:=τ) (d:=d)
    (q:=q) (χ:=χ) hu HS.graph.height_pos HS.graph.graph_cont
    ⟨HS.graph.left_end,HS.graph.right_end⟩ (fun y hy => (HS.graph.graph_value y hy).1)
    hEven hDiff hd p hqLam c₀ upper Z.Z P hGuard hdet hUpper

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_lower_oblique_actual_H_holomorphic_germ
