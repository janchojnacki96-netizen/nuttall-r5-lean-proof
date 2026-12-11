import Nuttall.DeficitIAnalyticEndpointChart
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-!
Branch transport on a connected, off-cut model support.  It uses the
same signed cover as the phase, without any continuity hypothesis
for chartQ or a global labeling of roots.
-/

namespace Nuttall.DeficitI.LensEndpointSupportBranch

open Complex Set
open Nuttall.DeficitI.AnalyticEndpointChart

noncomputable section

/-- The signed cubic identity itself gives a nonsingular formula for
the chosen square root away from the endpoint. -/
theorem coverL_eq_signed_phase_div
    {H Φ : ℂ→ℂ} {κ v l : ℂ} (hl : l≠0)
    (hSq : chartL H κ (v^2)=l)
    (hCube : coverL H κ v ^ 3 = -(3/4:ℂ)*Φ v) :
    coverL H κ v = (-(3/4:ℂ)*Φ v)/l := by
  apply (eq_div_iff hl).2
  have hsquare : coverL H κ v ^ 2=l := (coverL_square H κ v).trans hSq
  calc
    coverL H κ v * l = coverL H κ v ^ 3 := by rw [←hsquare]; ring
    _ = -(3/4:ℂ)*Φ v := hCube

/-- From one correctly normalized physical anchor the same branch is
principal everywhere on the preconnected model support.  The lift can
be the actual moved-cut root divided by its nonzero endpoint factor. -/
theorem connected_support_principal_cover
    {P : Set ℂ} {H Φ v : ℂ→ℂ} {κ l₀ : ℂ}
    (hpre : IsPreconnected P) (hSlit : P⊆Complex.slitPlane)
    (hv : ContinuousOn v P) (hΦ : ContinuousOn Φ (v '' P))
    (hSq : ∀ l∈P, chartL H κ ((v l)^2)=l)
    (hCube : ∀ l∈P, coverL H κ (v l) ^ 3 = -(3/4:ℂ)*Φ (v l))
    (hl₀ : l₀∈P) (hAnchor : 0<(coverL H κ (v l₀)).re) :
    ∀ l∈P,
      0<(coverL H κ (v l)).re ∧
      coverL H κ (v l)=Complex.exp (Complex.log l/2) ∧
      Φ (v l)= -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l) := by
  let U : ℂ→ℂ := fun l => coverL H κ (v l)
  have hne (l : ℂ) (hl : l∈P) : l≠0 := Complex.slitPlane_ne_zero (hSlit hl)
  have hS (l : ℂ) (hl : l∈P) : (U l)^2=l := (coverL_square H κ (v l)).trans (hSq l hl)
  have hF (l : ℂ) (hl : l∈P) : U l=(-(3/4:ℂ)*Φ (v l))/l :=
    coverL_eq_signed_phase_div (hne l hl) (hSq l hl) (hCube l hl)
  have hcomp : ContinuousOn (fun l => Φ (v l)) P :=
    hΦ.comp hv (fun l hl => ⟨l,hl,rfl⟩)
  have hratio : ContinuousOn (fun l => (-(3/4:ℂ)*Φ (v l))/l) P :=
    (continuousOn_const.mul hcomp).div continuousOn_id hne
  have hU : ContinuousOn U P := hratio.congr hF
  have hReal : ContinuousOn (fun l => (U l).re) P := Complex.continuous_re.comp_continuousOn hU
  have hImage : IsPreconnected ((fun l => (U l).re) '' P) := hpre.image _ hReal
  have hNoZero (l : ℂ) (hl : l∈P) : (U l).re≠0 := by
    intro h
    have hre := congrArg Complex.re (hS l hl)
    have him := congrArg Complex.im (hS l hl)
    simp only [pow_two,Complex.mul_re,h,zero_mul,zero_sub] at hre
    simp only [pow_two,Complex.mul_im,h,zero_mul,mul_zero,add_zero] at him
    rcases Complex.mem_slitPlane_iff.1 (hSlit hl) with hr | hi
    · nlinarith only [hre,hr,sq_nonneg (U l).im]
    · exact hi him.symm
  intro l hl
  have hPos : 0<(U l).re := by
    by_contra! h
    have hZero : (0:ℝ)∈(fun l => (U l).re) '' P :=
      hImage.Icc_subset ⟨l,hl,rfl⟩ ⟨l₀,hl₀,rfl⟩
        ⟨h,(show 0<(U l₀).re from hAnchor).le⟩
    obtain ⟨x,hx,hx₀⟩ := hZero
    exact hNoZero x hx hx₀
  have hRootSq : (l.sqrt)^2=l := by
    simpa only [Complex.sqrt] using (Complex.cpow_nat_inv_pow l (n:=2) (by decide))
  have hRootPos : 0<l.sqrt.re := by
    rw [Complex.sqrt,Complex.cpow_inv_two_re]
    apply Real.sqrt_pos.2
    rcases Complex.mem_slitPlane_iff.1 (hSlit hl) with hr|hi
    · positivity [norm_nonneg l]
    · have hB := (neg_le_abs l.re).trans_lt (Complex.abs_re_lt_norm.2 hi)
      linarith only [hB]
  have hp : U l=l.sqrt := by
    have h := hS l hl
    have hfactor : (U l-l.sqrt)*(U l+l.sqrt)=0 := by
      linear_combination h-hRootSq
    rcases mul_eq_zero.mp hfactor with h₁|h₂
    · exact sub_eq_zero.mp h₁
    · have hRe := congrArg Complex.re h₂
      simp only [Complex.add_re,Complex.zero_re] at hRe
      linarith only [hRe,hRootPos,hPos]
  have hExp : U l=Complex.exp (Complex.log l/2) :=
    hp.trans (sqrt_eq_exp (hne l hl))
  have hExp3 : (Complex.exp (Complex.log l/2))^3=
      Complex.exp ((3/2:ℂ)*Complex.log l) := by
    rw [← Complex.exp_nat_mul _ 3]
    congr 1
    ring
  have hPhase : Φ (v l)= -(4/3:ℂ)*(U l)^3 := by
    change Φ (v l)= -(4/3:ℂ)*coverL H κ (v l)^3
    rw [hCube l hl]
    ring
  refine ⟨hPos,hExp,?_⟩
  rw [hPhase,hExp,hExp3]

end

#print axioms Nuttall.DeficitI.LensEndpointSupportBranch.coverL_eq_signed_phase_div
#print axioms Nuttall.DeficitI.LensEndpointSupportBranch.connected_support_principal_cover

end Nuttall.DeficitI.LensEndpointSupportBranch
