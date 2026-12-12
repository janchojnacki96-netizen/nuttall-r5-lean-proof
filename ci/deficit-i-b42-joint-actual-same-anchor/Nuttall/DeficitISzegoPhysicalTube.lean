import Nuttall.DeficitISzegoLocalTubeBound
import Nuttall.DeficitIOuterLogPhysicalBound
import Nuttall.DeficitIPhysicalCutClearance
import Nuttall.DeficitIMellinWeight
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The physical Mellin logarithm supplies uniform data for the
nonconvex Szegő tube. Correction logs retain their already verified
principal branches. No bound on a matrix outer model is asserted. -/
namespace Nuttall.DeficitI.SzegoPhysicalTube

open Complex Set Metric
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.CurvedRoot
open scoped Topology

noncomputable section

/-- Bounding the two real components avoids a logarithm of a product. -/
theorem principalLog_norm_le_on_annulus {r R : ℝ} {w : ℂ}
    (hr : 0 < r) (hw₁ : r ≤ ‖w‖) (hw₂ : ‖w‖ ≤ R) :
    ‖Complex.log w‖ ≤ max |Real.log r| |Real.log R|+Real.pi := by
  have h₁ := Real.log_le_log hr hw₁
  have h₂ := Real.log_le_log (hr.trans_le hw₁) hw₂
  have hL : |Real.log ‖w‖| ≤ max |Real.log r| |Real.log R| := by
    refine abs_le.mpr ⟨?_,?_⟩
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans h₁)
    · exact h₂.trans ((le_abs_self _).trans (le_max_right _ _))
  calc
    ‖Complex.log w‖ ≤ |(Complex.log w).re|+|(Complex.log w).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := by
      rw [Complex.log_re,Complex.log_im]
      exact add_le_add hL (Complex.abs_arg_le_pi _)

/-- The harmless constant 73 comes from 65/L plus the zeta tail,
using e^x ≥ 1+x for the latter. -/
theorem physicalCorrectionBudget_le_div {Λ : ℝ} (hΛ : 128 ≤ Λ) :
    physicalCorrectionBudget Λ ≤ 73/Λ := by
  let x := (Λ-3)/2*Real.log 2
  have hlog : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left hlog (by linarith only [hΛ] : 0 ≤ (Λ-3)/2)
  have hx : Λ/8 ≤ x := by unfold x; linarith only [hmul,hΛ]
  have hE : Λ/8 ≤ Real.exp x := by
    have H := Real.add_one_le_exp x
    linarith only [H,hx]
  have hpos : 0 < Λ/8 := by linarith only [hΛ]
  have ht : (2:ℝ)^((3-Λ)/2) ≤ 8/Λ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      show Real.log 2*((3-Λ)/2) = -x by unfold x; ring,Real.exp_neg]
    simpa [one_div] using one_div_le_one_div_of_le hpos hE
  unfold physicalCorrectionBudget
  linarith only [ht,show (65:ℝ)/Λ+8/Λ=73/Λ by ring]

/-- At Λ = μ q/(log q)^2, the entire correction budget is at most
ρ = 1/(log q)^2 once the explicit logarithmic threshold holds.
Thus dividing the correction by the Cauchy radius costs no uniformity. -/
theorem scaledCorrectionBudget_at_log_radius {q μ : ℝ}
    (hq : 0 < q) (hμ : 0 < μ)
    (h₁ : 1 ≤ Real.log q) (hlarge : 15360/μ ≤ Real.log q) :
    let ρ := 1/(Real.log q)^2
    let Λ := μ*q/(Real.log q)^2
    0 < ρ ∧ ρ ≤ 1 ∧ 128 ≤ Λ ∧ physicalCorrectionBudget Λ ≤ ρ := by
  intro ρ Λ
  let ℓ := Real.log q
  have hℓ : 0 < ℓ := zero_lt_one.trans_le h₁
  have H := Real.pow_div_factorial_le_exp ℓ hℓ.le 5
  norm_num at H
  rw [show Real.exp ℓ = q from Real.exp_log hq] at H
  have hμℓ : 15360 ≤ ℓ*μ := (div_le_iff₀ hμ).mp hlarge
  have hlarge' : 128*ℓ^2 ≤ Λ := by
    change 128*ℓ^2 ≤ μ*q/ℓ^2
    apply (le_div_iff₀ (by positivity)).mpr
    have Hq := mul_le_mul_of_nonneg_left H hμ.le
    have Hℓ := mul_le_mul_of_nonneg_left hμℓ (by positivity : 0 ≤ ℓ^4)
    nlinarith only [Hq,Hℓ]
  have hℓsq : 1 ≤ ℓ^2 := by nlinarith only [h₁,sq_nonneg (ℓ-1)]
  have hΛ : 128 ≤ Λ := by linarith only [hlarge',hℓsq]
  have hρ : 0 < ρ := by change 0 < 1/ℓ^2; positivity
  have hρ₁ : ρ ≤ 1 := (div_le_one (by positivity : 0 < ℓ^2)).mpr hℓsq
  refine ⟨hρ,hρ₁,hΛ,(physicalCorrectionBudget_le_div hΛ).trans ?_⟩
  change 73/Λ ≤ 1/ℓ^2
  apply (div_le_div_iff₀ (by linarith only [hΛ]) (by positivity)).mpr
  nlinarith only [hlarge',hℓsq]

/-- The actual outer log is analytic on this strict Mellin half-plane.
This does not extend its branch into the other half-plane. -/
def physicalWeightLogDomain (d : ℝ) : Set ℂ := {w | 128 < d*w.re}

theorem weightLog_analyticOnNhd_physical_domain {d : ℝ} (hd : 0 < d) :
    AnalyticOnNhd ℂ (weightLog d) (physicalWeightLogDomain d) := by
  have hopen : IsOpen (physicalWeightLogDomain d) :=
    isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hopen
  have H : 128 < d*w.re := hw
  exact (weightLog_hasDerivAt hd H.le).differentiableAt.differentiableWithinAt

def physicalSzegoValueCap (δ Kmax : ℝ) : ℝ :=
  (7/4)*(max |Real.log (δ/2)| |Real.log (Kmax+1)|+Real.pi)+3/2

def physicalSzegoDerivativeCap (δ : ℝ) : ℝ := (7/4)/(δ/2)+3/2

theorem physicalSzegoValueCap_nonneg (δ Kmax : ℝ) :
    0 ≤ physicalSzegoValueCap δ Kmax := by
  unfold physicalSzegoValueCap
  have H : 0 ≤ max |Real.log (δ/2)| |Real.log (Kmax+1)| :=
    (abs_nonneg _).trans (le_max_left _ _)
  positivity

theorem weightLog_norm_le_physical_tube
    {d Λ δ Kmax : ℝ} {w : ℂ}
    (hd : 0 < d) (hδ : 0 < δ)
    (hΛ : 128 ≤ Λ) (hRe : Λ ≤ d*w.re) (hsmall : physicalCorrectionBudget Λ ≤ 1)
    (hw₁ : δ/2 ≤ ‖w‖) (hw₂ : ‖w‖ ≤ Kmax+1) :
    ‖weightLog d w‖ ≤ physicalSzegoValueCap δ Kmax := by
  have hlog := principalLog_norm_le_on_annulus (half_pos hδ) hw₁ hw₂
  have hcorr := correctionLog_norm_le_of_scaled_clearance hd hΛ hRe
  calc
    _ ≤ ‖(7/4:ℂ)*Complex.log w‖+‖correctionLog d w‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul,show ‖(7/4:ℂ)‖ = (7/4:ℝ) by norm_num]
      unfold physicalSzegoValueCap
      exact add_le_add (mul_le_mul_of_nonneg_left hlog (by norm_num))
        (hcorr.trans (by linarith only [hsmall]))

/-- The clipped source ball only needs a lower modulus bound at its
center and a separate radius-ρ Mellin guard there. -/
theorem weightLog_deriv_norm_le_clipped_source_ball
    {d Λ δ ρ a : ℝ} {w : ℂ} (hd : 0 < d) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hΛ : 128 ≤ Λ) (hguard : Λ ≤ d*(a/2-ρ))
    (hsmall : physicalCorrectionBudget Λ ≤ ρ)
    (hre : a/2 ≤ w.re) (hw : δ/2 ≤ ‖w‖) :
    ‖deriv (weightLog d) w‖ ≤ physicalSzegoDerivativeCap δ := by
  refine (weightLog_deriv_le_of_scaled_clearance hd hρ hΛ
    (hguard.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hre _) hd.le))).trans ?_
  unfold physicalSzegoDerivativeCap
  refine add_le_add (div_le_div_of_nonneg_left (by norm_num) (half_pos hδ) hw) ?_
  apply (div_le_iff₀ hρ).mpr
  exact mul_le_mul_of_nonneg_left hsmall (by norm_num)

def physicalSzegoGuard (a : ℝ) : Set ℂ := {w | a/2 ≤ w.re}

private theorem anyPhysicalGuard_into_domain {a d Λ ρ : ℝ}
    (hd : 0 < d) (hρ : 0 < ρ) (hΛ : 128 ≤ Λ) (hguard : Λ ≤ d*(a/2-ρ)) :
    physicalSzegoGuard a ⊆ physicalWeightLogDomain d := by
  intro w hw
  change a/2 ≤ w.re at hw
  change 128 < d*w.re
  exact ((hΛ.trans hguard).trans_lt
    (mul_lt_mul_of_pos_left (by linarith only [hρ] : a/2-ρ < a/2) hd)).trans_le
    (mul_le_mul_of_nonneg_left hw hd.le)

/-- Exact physical g in B40, with fixed δ/2 source balls clipped by
the convex Mellin guard. The separate target domain U is not assumed
convex and need not contain any entire fixed source ball. -/
theorem physicalSzegoLocalTubeData_of_bounds
    {a b Xr L δ Kmax d ρ Λ : ℝ} {χ χ' : ℝ → ℝ} {U : Set ℂ}
    (D : SzegoData a b Xr L 1 χ χ' (fun z : ℂ => z) univ)
    (hδ : 0 < δ) (hd : 0 < d) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hΛ : 128 ≤ Λ)
    (hguard : Λ ≤ d*(a/2-ρ)) (hsmall : physicalCorrectionBudget Λ ≤ ρ)
    (hU : IsOpen U) (hcut : curvedCut b χ ⊆ U)
    (hvalue : ∀ w ∈ U, a/2 ≤ w.re ∧ δ/2 ≤ ‖w‖ ∧ ‖w‖ ≤ Kmax+1)
    (hSource : ∀ s ∈ curvedCut b χ, ∀ z ∈ ball s (δ/2), δ/2 ≤ ‖z‖) :
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ χ' (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) := by
  have guardDom := anyPhysicalGuard_into_domain hd hρ hΛ hguard
  have Uguard : U ⊆ physicalSzegoGuard a := fun w hw => (hvalue w hw).1
  refine ⟨D,hU,Uguard.trans guardDom,convex_halfSpace_re_ge (a/2),Uguard,hcut,
    weightLog_analyticOnNhd_physical_domain hd,half_pos hδ,physicalSzegoValueCap_nonneg _ _,
    ?_,?_,?_⟩
  · intro w hw
    obtain ⟨hRe,hlo,hhi⟩ := hvalue w hw
    have H := hguard.trans (mul_le_mul_of_nonneg_left
      (by linarith only [hRe,hρ] : a/2-ρ ≤ w.re) hd.le)
    exact weightLog_norm_le_physical_tube hd hδ hΛ H (hsmall.trans hρ₁) hlo hhi
  · exact fun _ _ _ hz => guardDom hz.2
  · exact fun s hs z hz =>
      weightLog_deriv_norm_le_clipped_source_ball hd hδ hρ hΛ hguard hsmall hz.2
        (hSource s hs z hz.1)

theorem norm_exp_and_inverse_le {z : ℂ} {E : ℝ} (h : ‖z‖ ≤ E) :
    ‖Complex.exp z‖ ≤ Real.exp E ∧ ‖(Complex.exp z)⁻¹‖ ≤ Real.exp E := by
  have h₁ : z.re ≤ E := (Complex.re_le_norm z).trans h
  have H : |-z.re| ≤ ‖z‖ := by simpa only [abs_neg] using Complex.abs_re_le_norm z
  have h₂ : -z.re ≤ E := (le_abs_self (-z.re)).trans (H.trans h)
  constructor
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr h₁
  · rw [norm_inv,Complex.norm_exp,← Real.exp_neg]
    exact Real.exp_le_exp.mpr h₂

open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.RightStripGlobalGraphRegular
open Nuttall.DeficitI.PhysicalCutClearance

/-- All geometric inputs of the generic analytic adapter are taken
from the actual cut/tube package. -/
theorem physicalSzegoLocalTubeData_of_clearance
    {a b Xr L δ Kmax d ρ M Λ P : ℝ} {χ χ' : ℝ → ℝ}
    (D : SzegoData a b Xr L 1 χ χ' (fun z : ℂ => z) univ)
    (H : PhysicalCutTubeClearance a δ Kmax d ρ M P (curvedCut b χ))
    (hδ : 0 < δ) (hd : 0 < d) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hΛ : 128 ≤ Λ)
    (hguard : Λ ≤ d*(a/2-ρ)) (hsmall : physicalCorrectionBudget Λ ≤ ρ) :
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ χ' (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) :=
  physicalSzegoLocalTubeData_of_bounds D hδ hd hρ hρ₁ hΛ hguard hsmall
    H.tube_open H.cut_subset H.tube_pointwise (fun _ hs _ hz => H.cut_geometry.source_ball_norm hs hz)

/-- The graph input in B40 uses the existing completed phase graph
and its actual derivative, with the verified one-sided endpoint joins.
The identity test function supplies the numerator measurability. -/
theorem actualPhysicalGraph_identity_szegoData {C E Xr L : ℝ} (hE : 0 ≤ E)
    (hX : RightAnchor C E Xr) {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E) :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr
    (∀ y ∈ Ioo (-p 1) (p 1), |deriv χ y| ≤ L) →
    SzegoData (p 0) (p 1) Xr L 1 χ (deriv χ) (fun z : ℂ => z) univ := by
  intro χ hL
  obtain ⟨P,ha,_,_⟩ := saddleParamDomain_inputs hE hp
  have haX : p 0 < Xr := by linarith only [ha,hX.1,endpointRMax_pos C]
  have hpos := hX.2 p hp
  have Han {y : ℝ} (hy : y ∈ Ioo (-p 1) (p 1)) : AnalyticAt ℝ χ y :=
    closedZeroCoordinate_analyticAt P haX hpos hy
  refine ⟨P.b_pos,?_,fun _ hy => (Han hy).differentiableAt.hasDerivAt,
    fun _ hy => (Han hy).deriv.continuousAt.continuousWithinAt,
    closedZeroCoordinate_continuousOn hE hX hp,hL,?_,?_,
    isOpen_univ,convex_univ,subset_univ _,analyticOnNhd_id,?_⟩
  · intro y hy
    have H := zeroCoordinate_spec P haX hy (hpos y ⟨hy.1.le,hy.2.le⟩)
    rw [show χ y = _ from closedZeroCoordinate_eq_interior hy]
    exact ⟨H.1.1,H.1.2.le⟩
  · simpa only [neg_one_mul] using
      closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr (-1) (Or.inr rfl)
  · simpa only [one_mul] using
      closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr 1 (Or.inl rfl)
  · intro z _
    rw [(hasDerivAt_id' z).deriv,norm_one]

def physicalSzegoExponentCap (δ Kmax L : ℝ) : ℝ :=
  physicalSzegoValueCap δ Kmax/2+(2*Kmax+1)*
    (max (physicalSzegoDerivativeCap δ)
      (2*physicalSzegoValueCap δ Kmax/(δ/2))*(L+1)/2)

/-- Rank-independent bounds for the scalar D and its reciprocal on
the actual tube away from K. This does not estimate a matrix model. -/
theorem szegoFunction_norm_and_inv_norm_le_in_tube
    {a b Xr L δ Kmax d ρ M P : ℝ} {χ χ' : ℝ → ℝ}
    (H : PhysicalCutTubeClearance a δ Kmax d ρ M P (curvedCut b χ))
    (D : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ χ' (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hL : 0 ≤ L) {w : ℂ} (hw : w ∈ physicalCutTube (curvedCut b χ) (M*ρ))
    (hoff : w ∉ curvedCut b χ) :
    ‖szegoFunction a b χ χ' (weightLog d) w‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) ∧
    ‖(szegoFunction a b χ χ' (weightLog d) w)⁻¹‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) := by
  let A := cartPoint a b
  let B := cartPoint a (-b)
  have ho : -b ≤ b := by linarith only [D.graph.height_pos]
  have hA : A ∈ curvedCut b χ := by
    change (cartPoint a b).im ∈ Icc (-b) b ∧ (cartPoint a b).re = χ (cartPoint a b).im
    rw [cartPoint_re,cartPoint_im,D.graph.right_end]
    exact ⟨⟨ho,le_rfl⟩,rfl⟩
  have hB : B ∈ curvedCut b χ := by
    change (cartPoint a (-b)).im ∈ Icc (-b) b ∧ (cartPoint a (-b)).re = χ (cartPoint a (-b)).im
    rw [cartPoint_re,cartPoint_im,D.graph.left_end]
    exact ⟨⟨le_rfl,ho⟩,rfl⟩
  have hwA : w ≠ A := fun he => hoff (he.symm ▸ hA)
  have hwB : w ≠ B := fun he => hoff (he.symm ▸ hB)
  have hKmax : 0 ≤ Kmax := (norm_nonneg A).trans (H.cut_geometry.pointwise A hA).2.2
  have hR : 0 ≤ 2*Kmax+1 := by positivity
  have hsize := (H.tube_pointwise w hw).2.2
  have hdist {s : ℂ} (hs : s ∈ curvedCut b χ) : ‖w-s‖ ≤ 2*Kmax+1 :=
    (norm_sub_le _ _).trans (by linarith only [hsize,(H.cut_geometry.pointwise s hs).2.2])
  have hsquares : ‖curvedRoot a b χ w‖^2 ≤ (2*Kmax+1)^2 := by
    rw [curvedRoot_norm_sq hwA hwB,sq]
    exact mul_le_mul (hdist hA) (hdist hB) (norm_nonneg _) hR
  have hroot : ‖curvedRoot a b χ w‖ ≤ 2*Kmax+1 := by
    apply le_of_not_gt
    intro hn
    have E := pow_lt_pow_left₀ hn hR (by norm_num : 2 ≠ 0)
    exact (not_lt_of_ge hsquares) E
  let C := max (physicalSzegoDerivativeCap δ) (2*physicalSzegoValueCap δ Kmax/(δ/2))*(L+1)/2
  have hC : 0 ≤ C := by
    have hδ : 0 < δ := by linarith only [D.radius_pos]
    have hc : 0 ≤ max (physicalSzegoDerivativeCap δ) (2*physicalSzegoValueCap δ Kmax/(δ/2)) := by
      exact (div_nonneg (mul_nonneg (by norm_num) D.value_nonneg) (half_pos hδ).le).trans (le_max_right _ _)
    unfold C
    positivity
  have hE := (D.szegoExponent_norm_le hw hoff).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hroot hC))
  exact norm_exp_and_inverse_le (E:=physicalSzegoExponentCap δ Kmax L) hE

/-- The factor on the cut is the one with every theta term retained as in
the original Mellin weight. Only the absolutely convergent half-plane
is used in relating the series to the zeta function. -/
theorem exp_weightLog_eq_full_mellin_prefactor {d : ℝ} {w : ℂ}
    (hd : 0 < d) (hw : 128 ≤ d*w.re) :
    Complex.exp (weightLog d w) =
      w ^ (7/4:ℂ) * ratFactor d w * mellinZ ((d:ℂ)*w) * gammaFactor d w := by
  let s : ℂ := (1+(d:ℂ)*w)/2
  have hs : 1 < s.re := by
    unfold s
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith only [hw]
  rw [exp_weightLog hd hw]
  suffices H : zetaFactor d w = mellinZ ((d:ℂ)*w) by rw [H]
  change riemannZeta s = _
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs,mellinZ]
  congr 1
  funext n
  unfold dirichletTerm
  rw [show -(1+(d:ℂ)*w)/2 = -s by unfold s; ring,Complex.cpow_neg, Nat.cast_add,Nat.cast_one,one_div]

/-- End-to-end uniform scalar prefactor for actual physical saddles in
the complex window. The leading log uses the real geometric separation;
the two other scales are the small radius-ρ disks and the growing
positive real room in d w. No estimate for N or for a jump operator. -/
theorem actualPhysicalSzegoTube_with_clearance_eventually_same_anchor
    {C A₀ k : ℝ} (hA₀ : 0 < A₀) (hk : 0 < k) (hk₁ : k < 1) :
    ∃ Xr δ L : ℝ, 0 < δ ∧ 0 < L ∧ RightAnchor C (mellinEpsilonUpper A₀) Xr ∧
    ∀ M : ℝ, 0 < M →
    ∃ Q : ℕ, 0 < Q ∧
    ∀ q : ℕ, Q ≤ q → ∀ (hq : 0 < q) {X a b u h R lam : ℝ} (hX : 0 < X),
      Real.pi ≤ X → X ≤ A₀*(q:ℝ) →
      0<R → 0<u → 0≤b → (1/2:ℝ)≤lam → lam≤1+k/Real.log (q:ℝ) →
      let ε := (mellinW q X hq hX)⁻¹
      let d := 4*(q:ℝ)*ε
      let ρ := 1/(Real.log (q:ℝ))^2
      let χ := closedZeroCoordinate a b u h R lam ε Xr
      let Kmax := Xr+endpointRMax C
      let U := physicalCutTube (curvedCut b χ) (M*ρ)
      h = lam*R/(2+ε*R) → u = R-h → a = u-h → b^2 = 4*u*h →
      2/R = 1+ε*(Real.log u+1-C) →
      (![a,b,u,h,R,lam,ε] : PhaseParameterVector) ∈
        saddleParamDomain C (mellinEpsilonUpper A₀) ∧
      PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) ∧
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
        (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
        U (physicalWeightLogDomain d) (physicalSzegoGuard a) ∧
      ∀ w ∈ U, w ∉ curvedCut b χ →
        ‖szegoFunction a b χ (deriv χ) (weightLog d) w‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) ∧
        ‖(szegoFunction a b χ (deriv χ) (weightLog d) w)⁻¹‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) := by
  let E := mellinEpsilonUpper A₀
  let μ := mellinTipClearanceCoeff C A₀ k*mellinClearanceKappa k
  have hE : 0 ≤ E := (mellinEpsilonUpper_pos hA₀).le
  have hκ : 0 < mellinClearanceKappa k := by unfold mellinClearanceKappa; linarith
  have hμ : 0 < μ := mul_pos (mellinTipClearanceCoeff_pos hA₀ hk hk₁) hκ
  obtain ⟨Xr,δ,hδ,hXr,HC₀⟩ :=
    actualPhysicalCut_tube_clearance_eventually_same_anchor (C:=C) hA₀ hk hk₁
  obtain ⟨L,hL,_,_,HJ⟩ := exists_uniform_closedZeroCoordinate_interior_jet hE hXr
  refine ⟨Xr,δ,L,hδ,hL,hXr,?_⟩
  intro M hM
  obtain ⟨Q₀,_,HC⟩ := HC₀ M 128 hM (by norm_num)
  let U₀ := max 1 (15360/μ)
  obtain ⟨Q₁,hQ₁⟩ := exists_nat_gt (Real.exp U₀)
  have hQ₁pos : 0 < Q₁ := by exact_mod_cast (Real.exp_pos U₀).trans hQ₁
  refine ⟨max Q₀ Q₁,hQ₁pos.trans_le (le_max_right _ _),?_⟩
  intro q hqQ hq X a b u h R lam hX hπ hXA hR hu hb hl hLam ε d ρ χ Kmax U hS hU hA hb₂ hs
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqQ₁ : Q₁ ≤ q := (le_max_right _ _).trans hqQ
  have hqQ₁' : (Q₁:ℝ) ≤ q := by exact_mod_cast hqQ₁
  have hlog : U₀ ≤ Real.log (q:ℝ) := by
    have H := Real.log_le_log (Real.exp_pos U₀) (hQ₁.le.trans hqQ₁')
    simpa only [Real.log_exp] using H
  obtain ⟨hp,_,hguard,HT⟩ :=
    HC q ((le_max_left _ _).trans hqQ) hq hX hπ hXA hR hu hb hl hLam hS hU hA hb₂ hs
  have hL' {y : ℝ} (hy : y ∈ Ioo (-b) b) : |deriv χ y| ≤ L := (HJ hp y hy).2.1
  have Dg := actualPhysicalGraph_identity_szegoData hE hXr hp (fun _ hy => hL' hy)
  have hd : 0 < d := by
    have he : 0 < ε := inv_pos.mpr (mellinW_spec hq hX).1
    unfold d
    positivity
  obtain ⟨hρ,hρ₁,hΛ,hsmall⟩ :=
    scaledCorrectionBudget_at_log_radius hq' hμ ((le_max_left _ _).trans hlog)
      ((le_max_right _ _).trans hlog)
  have D := physicalSzegoLocalTubeData_of_clearance Dg HT hδ hd hρ hρ₁ hΛ hguard hsmall
  exact ⟨hp,HT,D,fun _ hw hoff => szegoFunction_norm_and_inv_norm_le_in_tube HT D hL.le hw hoff⟩

/-- Compatibility: choose a fixed positive width before using the common anchor. -/
theorem actualPhysicalSzegoTube_with_clearance_eventually
    {C A₀ k M : ℝ} (hA₀ : 0 < A₀) (hk : 0 < k) (hk₁ : k < 1) (hM : 0 < M) :
    ∃ Xr δ L : ℝ, 0 < δ ∧ 0 < L ∧ RightAnchor C (mellinEpsilonUpper A₀) Xr ∧
    ∃ Q : ℕ, 0 < Q ∧
    ∀ q : ℕ, Q ≤ q → ∀ (hq : 0 < q) {X a b u h R lam : ℝ} (hX : 0 < X),
      Real.pi ≤ X → X ≤ A₀*(q:ℝ) →
      0<R → 0<u → 0≤b → (1/2:ℝ)≤lam → lam≤1+k/Real.log (q:ℝ) →
      let ε := (mellinW q X hq hX)⁻¹
      let d := 4*(q:ℝ)*ε
      let ρ := 1/(Real.log (q:ℝ))^2
      let χ := closedZeroCoordinate a b u h R lam ε Xr
      let Kmax := Xr+endpointRMax C
      let U := physicalCutTube (curvedCut b χ) (M*ρ)
      h = lam*R/(2+ε*R) → u = R-h → a = u-h → b^2 = 4*u*h →
      2/R = 1+ε*(Real.log u+1-C) →
      (![a,b,u,h,R,lam,ε] : PhaseParameterVector) ∈
        saddleParamDomain C (mellinEpsilonUpper A₀) ∧
      PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) ∧
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
        (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
        U (physicalWeightLogDomain d) (physicalSzegoGuard a) ∧
      ∀ w ∈ U, w ∉ curvedCut b χ →
        ‖szegoFunction a b χ (deriv χ) (weightLog d) w‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) ∧
        ‖(szegoFunction a b χ (deriv χ) (weightLog d) w)⁻¹‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) := by
  obtain ⟨Xr,δ,L,hδ,hL,hXr,H⟩ := actualPhysicalSzegoTube_with_clearance_eventually_same_anchor (C:=C) hA₀ hk hk₁
  exact ⟨Xr,δ,L,hδ,hL,hXr,H M hM⟩

/-- Compatibility projection of the same scalar tube witness. -/
theorem actualPhysicalSzegoTube_eventually
    {C A₀ k M : ℝ} (hA₀ : 0 < A₀) (hk : 0 < k) (hk₁ : k < 1) (hM : 0 < M) :
    ∃ Xr δ L : ℝ, 0 < δ ∧ 0 < L ∧ RightAnchor C (mellinEpsilonUpper A₀) Xr ∧
    ∃ Q : ℕ, 0 < Q ∧
    ∀ q : ℕ, Q ≤ q → ∀ (hq : 0 < q) {X a b u h R lam : ℝ} (hX : 0 < X),
      Real.pi ≤ X → X ≤ A₀*(q:ℝ) →
      0<R → 0<u → 0≤b → (1/2:ℝ)≤lam → lam≤1+k/Real.log (q:ℝ) →
      let ε := (mellinW q X hq hX)⁻¹
      let d := 4*(q:ℝ)*ε
      let ρ := 1/(Real.log (q:ℝ))^2
      let χ := closedZeroCoordinate a b u h R lam ε Xr
      let Kmax := Xr+endpointRMax C
      let U := physicalCutTube (curvedCut b χ) (M*ρ)
      h = lam*R/(2+ε*R) → u = R-h → a = u-h → b^2 = 4*u*h →
      2/R = 1+ε*(Real.log u+1-C) →
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
        (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
        U (physicalWeightLogDomain d) (physicalSzegoGuard a) ∧
      ∀ w ∈ U, w ∉ curvedCut b χ →
        ‖szegoFunction a b χ (deriv χ) (weightLog d) w‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) ∧
        ‖(szegoFunction a b χ (deriv χ) (weightLog d) w)⁻¹‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) := by
  obtain ⟨Xr,δ,L,hδ,hL,hXr,Q,hQ,H⟩ :=
    actualPhysicalSzegoTube_with_clearance_eventually (C:=C) hA₀ hk hk₁ hM
  refine ⟨Xr,δ,L,hδ,hL,hXr,Q,hQ,?_⟩
  intro q hqQ hq X a b u h R lam hX hπ hXA hR hu hb hl hLam ε d ρ χ Kmax U hS hU hA hb₂ hs
  exact (H q hqQ hq hX hπ hXA hR hu hb hl hLam hS hU hA hb₂ hs).2.2


end
end Nuttall.DeficitI.SzegoPhysicalTube

#print axioms Nuttall.DeficitI.SzegoPhysicalTube.actualPhysicalSzegoTube_with_clearance_eventually

#print axioms Nuttall.DeficitI.SzegoPhysicalTube.actualPhysicalSzegoTube_with_clearance_eventually_same_anchor
