import Nuttall.DeficitIActualCutCircleFiniteAngles
import Nuttall.DeficitIPhysicalMomentSourceGeometry

/-! The literal D1 upward source meets each physical circle in at
most its cut contact and its outward vertical attachment. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph Nuttall.DeficitI.RightStripGlobalGraphEnds

noncomputable section

set_option autoImplicit false

private theorem norm_eq_abs_im_of_re_zero {w : ℂ} (h : w.re=0) : ‖w‖=|w.im| := by
  have hW : w=(w.im:ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,h]
  conv_lhs => rw [hW]
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

/-- Neither physical circle has an intersection with the opposite
original ray. Its own original ray contributes exactly the already
chosen outward attachment of the D8 ray. -/
theorem actual_upward_rays_circle_singleton (a : ℝ) {b ρ : ℝ} (tip : Bool)
    (hρ : 0<ρ) (hb : ρ≤b) :
    let z := d8CircleCenter a b tip
    physicalUpwardRayCarrier a b ∩ {y : ℂ | ‖y-z‖=ρ}={d8CircleRay a b ρ tip 0} := by
  intro z
  let V := d8CircleRay a b ρ tip 0
  let σ : ℝ := if tip then 1 else -1
  have hσ : σ=1 ∨ σ= -1 := by cases tip <;> simp [σ]
  have hzR : z.re=a := by cases tip <;> simp [z,d8CircleCenter,cauchyD8CircleCenter]
  have hzI : z.im=σ*b := by cases tip <;> simp [z,σ,d8CircleCenter,cauchyD8CircleCenter]
  have hVR : V.re=a := by
    cases tip <;> simp [V,d8CircleRay,d8CircleCenter,d8CircleRadial,cauchyCircleOutRay,
      cauchyD8CircleCenter,Complex.mul_re,Complex.mul_im]
  have hVI : V.im=σ*(b+ρ) := by
    cases tip <;> simp [V,σ,d8CircleRay,d8CircleCenter,d8CircleRadial,cauchyCircleOutRay,
      cauchyD8CircleCenter,Complex.mul_re,Complex.mul_im] <;> ring
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    have hyR : y.re=a := hy.1.1
    have hyI : y.im≤ -b ∨ b≤y.im := hy.1.2
    have hN : ‖y-z‖=ρ := hy.2
    rw [norm_eq_abs_im_of_re_zero (by rw [Complex.sub_re,hyR,hzR,sub_self]),
      Complex.sub_im,hzI] at hN
    have H : y.im=σ*(b+ρ) := by
      rcases hσ with hs|hs
      · simp only [hs,one_mul] at hN ⊢
        rcases hyI with hOpp|hSame
        · rw [abs_of_nonpos (by linarith only [hOpp,hρ,hb] : y.im-b≤0)] at hN
          linarith only [hN,hOpp,hρ,hb]
        · rw [abs_of_nonneg (sub_nonneg.mpr hSame)] at hN
          linarith only [hN]
      · simp only [hs,neg_one_mul,sub_neg_eq_add] at hN ⊢
        rcases hyI with hSame|hOpp
        · rw [abs_of_nonpos (by linarith only [hSame] : y.im+b≤0)] at hN
          linarith only [hN]
        · rw [abs_of_nonneg (by linarith only [hOpp,hρ,hb] : 0≤y.im+b)] at hN
          linarith only [hN,hOpp,hρ,hb]
    exact mem_singleton_iff.mpr (Complex.ext (hyR.trans hVR.symm) (H.trans hVI.symm))
  · intro y hy
    rw [mem_singleton_iff.mp hy]
    refine ⟨⟨hVR,?_⟩,?_⟩
    · rw [hVI]
      rcases hσ with h|h
      · right; rw [h,one_mul]; linarith only [hρ]
      · left; rw [h,neg_one_mul]; linarith only [hρ]
    · change ‖V-z‖=ρ
      rw [norm_eq_abs_im_of_re_zero (by rw [Complex.sub_re,hVR,hzR,sub_self]),
        Complex.sub_im,hVI,hzI]
      rcases hσ with h|h <;> rw [h] <;> ring_nf <;> simp [abs_of_pos hρ]

/-- The literal D1 Mellin source excludes finitely many angles on
each physical disk circle, uniformly on the chosen actual phase
family. This does not remove any lens lip. -/
theorem exists_actual_original_source_circle_finite_angles (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ (P : PhaseParameterVector) (X : ℝ), P∈saddleParamDomain C E →
      RightAnchor C E X →
      ∀ (tip : Bool) (ρ : ℝ), 0<ρ → ρ≤η →
        let χ := closedZeroCoordinate (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X
        let z := d8CircleCenter (P 0) (P 1) tip
        (Ico 0 (2*Real.pi) ∩ (cauchyCirclePoint z (d8CircleRadial tip) ρ) ⁻¹'
          range (physicalMomentPoint (P 0) (P 1) χ)).Finite := by
  obtain ⟨η,hη,hK⟩ := exists_actual_cut_circle_singleton C E hE
  let η₀ := min η (endpointBMin C E)
  refine ⟨η₀,lt_min hη (endpointBMin_pos hE),?_⟩
  intro P X hP hX tip ρ hρ hρη χ z
  have hBlo : endpointBMin C E≤P 1 := by simpa [parameterLower] using hP.1.1 1
  have hrη : ρ≤η := hρη.trans (min_le_left _ _)
  have hrb : ρ≤P 1 := hρη.trans ((min_le_right _ _).trans hBlo)
  have hL : χ (-P 1)=P 0 := by
    simpa only [neg_one_mul] using
      closedZeroCoordinate_tip (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X (-1) (Or.inr rfl)
  have hR : χ (P 1)=P 0 := by
    simpa only [one_mul] using
      closedZeroCoordinate_tip (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X 1 (Or.inl rfl)
  obtain ⟨w,hw⟩ := hK P X hP hX tip ρ hρ hrη
  have hv : physicalUpwardRayCarrier (P 0) (P 1) ∩ {y : ℂ | ‖y-z‖=ρ}=
      {d8CircleRay (P 0) (P 1) ρ tip 0} := actual_upward_rays_circle_singleton _ tip hρ hrb
  apply cauchyCircle_finite_contact_angles (d8CircleRadial_unit tip) hρ
  rw [physicalMomentPoint_range_eq ⟨hL,hR⟩,union_inter_distrib_right,hw,hv]
  exact (finite_singleton _).union (finite_singleton _)

end

#print axioms Nuttall.DeficitI.actual_upward_rays_circle_singleton
#print axioms Nuttall.DeficitI.exists_actual_original_source_circle_finite_angles

end Nuttall.DeficitI
