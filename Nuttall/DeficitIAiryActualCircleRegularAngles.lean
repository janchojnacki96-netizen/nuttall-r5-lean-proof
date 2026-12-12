import Nuttall.DeficitIActualCutCircleFiniteAngles
import Nuttall.DeficitILensActualCircleArgLevels

/-! The exact finite exceptions for the Airy value on both physical
circles. This does not prescribe the arclength operator or assert
bank continuity at an omitted node. -/
namespace Nuttall.DeficitI

open Complex Metric Set
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.RightStripGlobalGraph Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.TruncatedDeformation
open scoped ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- An even physical cut coordinate identifies membership under
complex conjugation, not the analytic banks at a cut point. -/
theorem conj_mem_curvedCut_iff_of_even_height
    {b : ℝ} {χ : ℝ→ℝ} (hχ : ∀ y∈Icc (-b) b, χ (-y)=χ y) {z : ℂ} :
    conj z∈curvedCut b χ ↔ z∈curvedCut b χ := by
  change ((conj z).im∈Icc (-b) b ∧ (conj z).re=χ (conj z).im) ↔
    (z.im∈Icc (-b) b ∧ z.re=χ z.im)
  rw [Complex.conj_im,Complex.conj_re]
  constructor
  · rintro ⟨hy,hz⟩
    have h : z.im∈Icc (-b) b := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    exact ⟨h,hz.trans (hχ _ h)⟩
  · rintro ⟨hy,hz⟩
    exact ⟨⟨by linarith only [hy.2],by linarith only [hy.1]⟩,hz.trans (hχ _ hy).symm⟩

/-- Pull back the actual physical exceptions to one half-open
angular turn. The old ray is omitted by its chart argument zero;
the two oblique points are the actual first exits; the new ray is
the actual upward attachment. No angle is removed on a hypothetical
circle of equal model radius. -/
theorem actual_circle_airy_finite_regular_angles
    {a b dlo dhi ρ : ℝ} {χ : ℝ→ℝ}
    {Lc chart F₁ F₂ : ℂ→ℂ} {A : ℂ}
    (Q : Scales)
    (hA : A=cartPoint a b)
    (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (DC : Chart Q A chart F₁ F₂ D.Z D.Z₁ 1)
    (hχ : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (hρ : 0<ρ) (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S) (hdhi : 0<dhi)
    (hCut : (curvedCut b χ ∩ {w : ℂ | ‖w-A‖=ρ}).Finite)
    (rExit : Bool→ℝ) (lower : Bool) :
    let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
    ∃ bad : Set ℝ, bad.Finite ∧
      ∀ θ∈Ico (0:ℝ) (2*Real.pi) \ bad,
        let v := γ θ
        let w := if lower then conj v else v
        ‖w-A‖=ρ ∧ v∉curvedCut b χ ∧ w∉curvedCut b χ ∧
          (∀ j, w≠D.Z (lensRay j (rExit j))) ∧
          (chart w).arg≠0 ∧ w≠cartPoint a b+ρ•Complex.I := by
  subst A
  intro γ
  let T := Ico (0:ℝ) (2*Real.pi)
  let C₀ := {w : ℂ | ‖w-cartPoint a b‖=ρ}
  let old := {w : ℂ | ‖w-cartPoint a b‖=ρ ∧ (chart w).arg∈({0} : Set ℝ)}
  let lips := Set.range (fun j : Bool => D.Z (lensRay j (rExit j)))
  let upperBad := insert (cartPoint a b+ρ•Complex.I) (lips ∪ ((curvedCut b χ ∩ C₀) ∪ old))
  let physBad := if lower then conj '' upperBad else upperBad
  have hOld : old.Finite :=
    actual_circle_chart_finite_arg_levels D DC hρ.le hρR hρS hdhi (finite_singleton (0:ℝ))
  have hUpper : upperBad.Finite :=
    ((Set.finite_range _).union (hCut.union hOld)).insert _
  have hPhys : physBad.Finite := by
    cases lower
    · exact hUpper
    · exact hUpper.image _
  have hFinite : (T ∩ γ ⁻¹' physBad).Finite := by
    cases lower
    · change (Ico 0 (2*Real.pi) ∩
          cauchyCirclePoint (cauchyD8CircleCenter a b) Complex.I ρ ⁻¹' physBad).Finite
      exact cauchyCircle_finite_contact_angles Complex.norm_I hρ (hPhys.inter_of_left _)
    · change (Ico 0 (2*Real.pi) ∩
          cauchyCirclePoint (cauchyD8CircleCenter a (-b)) (-Complex.I) ρ ⁻¹' physBad).Finite
      apply cauchyCircle_finite_contact_angles (by simp) hρ
      exact hPhys.inter_of_left _
  refine ⟨T ∩ γ ⁻¹' physBad,hFinite,?_⟩
  intro θ hθ v w
  have hV : v∉physBad := fun H => hθ.2 ⟨hθ.1,H⟩
  have hW : w∉upperBad := by
    intro hw
    apply hV
    cases lower
    · exact hw
    · change v∈conj '' upperBad
      exact ⟨w,hw,by simp [w]⟩
  have hCenter (y : ℝ) : cauchyD8CircleCenter a y=cartPoint a y := by
    apply Complex.ext <;> simp [cauchyD8CircleCenter]
  have hwRadius : ‖w-cartPoint a b‖=ρ := by
    cases lower
    · change ‖cauchyD8UpperCircle a b ρ θ-cartPoint a b‖=ρ
      rw [←hCenter b]
      exact cauchyCirclePoint_norm_sub_center Complex.norm_I hρ.le _ _
    · have H : ‖v-cauchyD8CircleCenter a (-b)‖=ρ :=
        cauchyCirclePoint_norm_sub_center (by simp : ‖-Complex.I‖=1) hρ.le _ _
      have hc : conj (cauchyD8CircleCenter a (-b))=cartPoint a b := by
        rw [hCenter]
        apply Complex.ext <;> simp
      change ‖conj v-cartPoint a b‖=ρ
      rw [←hc,←map_sub,Complex.norm_conj]
      exact H
  have hwOff : w∉curvedCut b χ := fun H =>
    hW (Set.mem_insert_of_mem _ (Or.inr (Or.inl ⟨H,hwRadius⟩)))
  have hvOff : v∉curvedCut b χ := by
    cases lower
    · exact hwOff
    · exact fun H => hwOff ((conj_mem_curvedCut_iff_of_even_height hχ).2 H)
  have hL (j : Bool) (hj : w=D.Z (lensRay j (rExit j))) : False :=
    hW (Set.mem_insert_of_mem _ (Or.inl ⟨j,hj.symm⟩))
  have hO (H : (chart w).arg=0) : False :=
    hW (Set.mem_insert_of_mem _ (Or.inr (Or.inr ⟨hwRadius,mem_singleton_iff.mpr H⟩)))
  have hNew (H : w=cartPoint a b+ρ•Complex.I) : False :=
    hW ((Set.mem_insert_iff).2 (Or.inl H))
  exact ⟨hwRadius,hvOff,hwOff,hL,hO,hNew⟩

end

#print axioms Nuttall.DeficitI.conj_mem_curvedCut_iff_of_even_height
#print axioms Nuttall.DeficitI.actual_circle_airy_finite_regular_angles

end Nuttall.DeficitI
