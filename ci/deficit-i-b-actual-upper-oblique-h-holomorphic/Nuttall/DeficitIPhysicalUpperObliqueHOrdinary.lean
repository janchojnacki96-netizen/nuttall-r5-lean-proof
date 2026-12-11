import Nuttall.DeficitIPhysicalUpperObliquePTraces
import Nuttall.DeficitIPhysicalUpperObliqueLensLabels
import Nuttall.DeficitIPhysicalObliquePhaseScale
import Nuttall.DeficitIPhysicalCurvedGOffCut
import Nuttall.DeficitIPhysicalY2OffSourceHolomorphic
import Nuttall.DeficitIPhysicalUpperExitCommonHTrace
import Nuttall.DeficitIPhysicalUpperExitHAnalyticBridge
import Mathlib.Tactic
import Mathlib.Analysis.Analytic.Polynomial

namespace Nuttall.DeficitI

open Complex Filter Metric Set MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot CurvedQuarterRoot LowerEndpointGraph PhysicalPhaseAdapter
open OuterLog OuterModel PhysicalCutClearance
open SzegoLocalTubeBound SzegoRegularizedTrace SzegoInfinity SzegoPhysicalTube
open Airy Airy.Saddle
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2300000 in
theorem physical_upper_oblique_actual_H_analytic_branches
    {n q : ℕ} (c₀ : Fin n → ℂ)
    {a b u h R lam eps τ Xr δ Kmax d ρ M L η B G₀ r s dlo dhi K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} {A : ℂ} {Lchart : ℂ → ℂ}
    (hq : 0 < q) (hu : 0 < u) (hd : 0 < d) (hρ : 0 ≤ ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G₀ χ (deriv χ) (weightLog d) U V W)
    (Z : PhysicalEndpointInverseCertificate A Lchart r s dlo dhi K)
    {l₀ : ℂ} (hl₀ : l₀ ∈ closedBall (0:ℂ) s) (hSlit : l₀ ∈ slitPlane)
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
    φ l₀ = -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l₀) →
    (∀ (side : Bool) (i : Fin 1) (j : Fin 2),
      AnalyticAt ℂ (fun l => (S side l*(P side l)⁻¹) i j) l₀) ∧
    S true l₀*(P true l₀)⁻¹ = S false l₀*(P false l₀)⁻¹ ∧
    ∀ᶠ l in 𝓝 l₀, ∀ side : Bool, physicalUpperObliqueOpenSide upper side l →
      Sraw l*(P side l)⁻¹ = S side l*(P side l)⁻¹ := by
  intro ray ζ Glog t f N P G φ Y S Sraw hphase
  obtain ⟨hζ,harg,hφ⟩ := physical_oblique_principal_phase_scale hq hSlit hθ hphase
  have hP (side : Bool) : (∀ i j, AnalyticAt ℂ (fun l => P side l i j) l₀) ∧
      (P side l₀).det ≠ 0 := by
    have H := physical_upper_oblique_P_ordinary_traces hd hρ HT HS Z hl₀ hK hClear upper hζ side
    exact ⟨H.1,H.2.2⟩
  have hZG : AnalyticAt ℂ Z.Z l₀ := Z.analytic l₀ hl₀
  have hz := actual_curvedG_and_phase_analytic_nonreal_off_cut (u:=u) (h:=h) (R:=R)
    (lam:=lam) (ε:=eps) HS.graph.height_pos hu HS.graph.graph_cont HS.graph.left_end
    HS.graph.right_end (fun y hy => (HS.graph.graph_value y hy).1) hK hIm
  have hGc : AnalyticAt ℂ G l₀ := hz.1.comp hZG
  have hφc : AnalyticAt ℂ φ l₀ := hz.2.comp hZG
  have hlog : AnalyticAt ℂ Glog l₀ :=
    (weightLog_analyticOnNhd_physical_domain hd _ hClear).comp (Z.analytic l₀ hl₀)
  have hfc : AnalyticAt ℂ f l₀ := hlog.cexp
  have hY₁ : AnalyticAt ℂ (fun l => Y l 0) l₀ := by
    change AnalyticAt ℂ (fun l => (kernelPolynomial c₀).eval (Z.Z l)) l₀
    have Hp : AnalyticAt ℂ (fun z : ℂ => (kernelPolynomial c₀).eval z) (Z.Z l₀) :=
      (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (kernelPolynomial c₀)) _ (mem_univ _)
    exact Hp.comp hZG
  have hY₂phys : AnalyticAt ℂ
      (fun w => physicalHomogeneousY c₀ a b χ q τ d w 1) (Z.Z l₀) := by
    let Vₛ := (range (physicalMomentPoint a b χ))ᶜ
    have hClosed := physicalMomentPoint_isClosed_range HS.graph.graph_cont
      (show χ (-b)=a ∧ χ b=a from ⟨HS.graph.left_end,HS.graph.right_end⟩)
    have hOp : IsOpen Vₛ := hClosed.isOpen_compl
    have hDiff : DifferentiableOn ℂ (fun w => physicalHomogeneousY c₀ a b χ q τ d w 1) Vₛ := by
      intro w hw
      exact (physicalY2_hasDerivAt_off_actual_source c₀ (q:=q) (τ:=τ) (d:=d)
        HS.graph.height_pos HS.graph.graph_cont ⟨HS.graph.left_end,HS.graph.right_end⟩ hw hg
        ).differentiableAt.differentiableWithinAt
    exact hDiff.analyticOnNhd hOp _ hOff
  have hY₂ : AnalyticAt ℂ (fun l => Y l 1) l₀ := hY₂phys.comp hZG
  have hS (side : Bool) (i : Fin 1) (j : Fin 2) :
      AnalyticAt ℂ (fun l => S side l i j) l₀ := by
    let g := fun l => (q:ℂ)*(G l-ell/2)
    let α := fun l => physicalSLensCoefficient (physicalUpperObliqueRegion upper side) q (f l) (φ l)
    have hgc : AnalyticAt ℂ g l₀ := analyticAt_const.mul (hGc.sub analyticAt_const)
    have hα : AnalyticAt ℂ α l₀ := by
      have hi : AnalyticAt ℂ (fun l => (f l)⁻¹) l₀ := hfc.inv (Complex.exp_ne_zero _)
      have he : AnalyticAt ℂ (fun l => Complex.exp (-((q:ℂ)*φ l))) l₀ :=
        (analyticAt_const.mul hφc).neg.cexp
      dsimp only [α]
      cases upper <;> cases side <;>
        simp only [physicalUpperObliqueRegion,physicalSLensCoefficient,Bool.false_eq_true,if_false,ite_true] <;>
        first | exact analyticAt_const | exact hi.mul he | exact (hi.mul he).neg
    have hm : AnalyticAt ℂ (fun l => Complex.exp (-g l)) l₀ := hgc.neg.cexp
    have hp : AnalyticAt ℂ (fun l => Complex.exp (g l)) l₀ := hgc.cexp
    have H (l : ℂ) := physicalYUSRow_entries (physicalUpperObliqueRegion upper side) q ell
      (G l) (f l) (φ l) (Y l 0) (Y l 1)
    have h₀ (l : ℂ) :
        physicalYUSRow (physicalUpperObliqueRegion upper side) q ell
          (G l) (f l) (φ l) (Y l 0) (Y l 1) 0 =
        Y l 0*Complex.exp (-g l) + (Y l 1*Complex.exp (g l))*α l := (H l).1
    have h₁ (l : ℂ) :
        physicalYUSRow (physicalUpperObliqueRegion upper side) q ell
          (G l) (f l) (φ l) (Y l 0) (Y l 1) 1 =
        Y l 1*Complex.exp (g l) := (H l).2
    fin_cases j
    · change AnalyticAt ℂ (fun l =>
        physicalYUSRow (physicalUpperObliqueRegion upper side) q ell
          (G l) (f l) (φ l) (Y l 0) (Y l 1) 0) l₀
      simp_rw [h₀]
      exact (hY₁.mul hm).add ((hY₂.mul hp).mul hα)
    · change AnalyticAt ℂ (fun l =>
        physicalYUSRow (physicalUpperObliqueRegion upper side) q ell
          (G l) (f l) (φ l) (Y l 0) (Y l 1) 1) l₀
      simp_rw [h₁]
      exact hY₂.mul hp
  constructor
  · intro side i j
    have hi (i j : Fin 2) : AnalyticAt ℂ (fun l => (P side l)⁻¹ i j) l₀ :=
      upper_nonsingular_matrix_inverse_entry_analyticAt (hP side).1 (hP side).2 i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact ((hS side i 0).mul (hi 0 j)).add ((hS side i 1).mul (hi 1 j))
  constructor
  · let E := N l₀*d7Weight (t l₀)*d7B0Inverse (ζ l₀) (ζ l₀).arg
    have ht : t l₀ ≠ 0 := Complex.exp_ne_zero _
    have hf : (t l₀)^2 = f l₀ := by
      dsimp only [t,f]
      rw [pow_two,← Complex.exp_add]
      congr 1
      ring
    have hφ' : -(4/3:ℂ)*d7PolarPower ‖ζ l₀‖ (ζ l₀).arg (3/2) = (q:ℂ)*φ l₀ := by
      rw [harg]
      exact hφ
    have hp : (E * physicalAiryMatrix (ζ l₀) (if upper then Ray.upperOblique else Ray.lowerOblique).minusSide *
        d7Tail (ζ l₀) (ζ l₀).arg (t l₀)).det ≠ 0 := by
      simpa only [P, E, ray, d7Tail, mul_assoc, Bool.false_eq_true, if_false] using (hP false).2
    have H := physicalOblique_H_cancel upper q E (ζ l₀) (ζ l₀).arg
      (t l₀) (f l₀) (φ l₀) ell (G l₀) (Y l₀ 0) (Y l₀ 1) ht hf hφ' hp
    simp only [P, E, ray, S, d7Tail, mul_assoc, Bool.false_eq_true, if_false, ite_true] at H ⊢
    exact H
  · filter_upwards [physical_upper_oblique_lens_label_eventually hSlit upper hθ] with l hl
    intro side hside
    dsimp only [Sraw,S]
    rw [hl side hside]

set_option maxHeartbeats 2300000 in
theorem physical_upper_oblique_actual_H_continuousAt
    {n q : ℕ} (c₀ : Fin n → ℂ)
    {a b u h R lam eps τ Xr δ Kmax d ρ M L η B G₀ r s dlo dhi K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} {A : ℂ} {Lchart : ℂ → ℂ}
    (hq : 0 < q) (hu : 0 < u) (hd : 0 < d) (hρ : 0 ≤ ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G₀ χ (deriv χ) (weightLog d) U V W)
    (Z : PhysicalEndpointInverseCertificate A Lchart r s dlo dhi K)
    {l₀ : ℂ} (hl₀ : l₀ ∈ closedBall (0:ℂ) s) (hSlit : l₀ ∈ slitPlane)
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
    φ l₀ = -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l₀) →
    (∀ side : Bool, ContinuousAt (fun l => S side l*(P side l)⁻¹) l₀) ∧
    S true l₀*(P true l₀)⁻¹ = S false l₀*(P false l₀)⁻¹ ∧
    ∀ᶠ l in 𝓝 l₀, ∀ side : Bool, physicalUpperObliqueOpenSide upper side l →
      Sraw l*(P side l)⁻¹ = S side l*(P side l)⁻¹ := by
  intro ray ζ Glog t f N P G φ Y S Sraw hphase
  have H := physical_upper_oblique_actual_H_analytic_branches c₀
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (eps:=eps) (τ:=τ)
    hq hu hd hρ HT HS Z hl₀ hSlit hK hOff hIm hClear hg upper ell hθ hphase
  refine ⟨?_,H.2⟩
  intro side
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact (H.1 side i j).continuousAt

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_oblique_actual_H_continuousAt

#print axioms Nuttall.DeficitI.physical_upper_oblique_actual_H_analytic_branches
