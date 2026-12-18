import Nuttall.DeficitIRightStripGlobalGraphEnds
import Nuttall.DeficitICurvedRoot
import Nuttall.DeficitICauchyLensCirclePartition
import Mathlib.Tactic

/-! Genuine all-circle exclusion for the physical middle cut.
The local analytic endpoint extension is used only in its proven
range; it is not identified with the derivative of the global
height function outside that range. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph Nuttall.DeficitI.RightStripGlobalGraphEnds
open scoped Matrix

noncomputable section

set_option autoImplicit false

/-- Finite physical contact points give finitely many angles on
one complete turn, with the periodic endpoint counted only once. -/
theorem cauchyCircle_finite_contact_angles {z o : ℂ} {ρ : ℝ} {K : Set ℂ}
    (ho : ‖o‖=1) (hρ : 0<ρ)
    (hf : (K ∩ {w : ℂ | ‖w-z‖=ρ}).Finite) :
    (Ico 0 (2*Real.pi) ∩ (cauchyCirclePoint z o ρ) ⁻¹' K).Finite := by
  let T := Ico 0 (2*Real.pi) ∩ (cauchyCirclePoint z o ρ) ⁻¹' K
  have hInj : InjOn (cauchyCirclePoint z o ρ) T :=
    (cauchyLensCirclePoint_Ico_injOn ho hρ).mono (fun _ ht => ht.1)
  have hSub : cauchyCirclePoint z o ρ '' T ⊆ K ∩ {w : ℂ | ‖w-z‖=ρ} := by
    rintro w ⟨t,ht,rfl⟩
    exact ⟨ht.2,cauchyCirclePoint_norm_sub_center ho hρ.le z t⟩
  exact Set.Finite.of_finite_image (hf.subset hSub) hInj

/-- One radius cap works for both circles on the actual indexed
phase graph. Every point of the **whole** cut on either circle
is its unique collar crossing. -/
theorem exists_actual_cut_circle_singleton (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ (P : PhaseParameterVector) (X : ℝ), P∈saddleParamDomain C E →
      RightAnchor C E X →
      ∀ (tip : Bool) (ρ : ℝ), 0<ρ → ρ≤η →
        let χ := closedZeroCoordinate (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X
        let z := d8CircleCenter (P 0) (P 1) tip
        ∃ w : ℂ, curvedCut (P 1) χ ∩ {v : ℂ | ‖v-z‖=ρ} = {w} := by
  obtain ⟨η,hη,M₁,hM₁,M₂,_,hCollar⟩ := exists_uniform_closedZeroCoordinate_end_collars C E hE
  let η₀ := min η (endpointBMin C E)
  have hη₀ : 0<η₀ := lt_min hη (endpointBMin_pos hE)
  refine ⟨η₀,hη₀,?_⟩
  intro P X hP hX tip ρ hρ hρη χ z
  let a := P 0
  let b := P 1
  let σ : ℝ := if tip then 1 else -1
  have hσ : σ=1 ∨ σ= -1 := by cases tip <;> simp [σ]
  have hIn : -σ=1 ∨ -σ= -1 := by rcases hσ with hs|hs <;> simp [hs]
  have hzR : z.re=a := by cases tip <;> simp [z,a,d8CircleCenter,cauchyD8CircleCenter]
  have hzI : z.im=σ*b := by
    cases tip <;> simp [z,σ,b,d8CircleCenter,cauchyD8CircleCenter]
  have hBlo : endpointBMin C E≤b := by simpa [b,parameterLower] using hP.1.1 1
  have hηb : η₀≤b := (min_le_right _ _).trans hBlo
  have hη' : η₀≤η := min_le_left _ _
  obtain ⟨x,v,_,hx,_⟩ := hCollar hP hX hσ
  let x₀ (r : ℝ) := x r-a
  have hx0 : x₀ 0=0 := by
    have H := (hx 0 ⟨le_rfl,hη.le⟩).1
    rw [mul_zero,sub_zero,closedZeroCoordinate_tip _ _ _ _ _ _ _ _ _ hσ] at H
    simp [x₀,H,a]
  have D : CauchyPhaseTipGraphData x₀ v η₀ M₁ := by
    refine ⟨hη₀.le,hM₁.le,hx0,?_,?_⟩
    · intro r hr
      exact ((hx r ⟨hr.1,hr.2.trans hη'⟩).2.1).sub_const a
    · intro r hr
      have H := (hx r ⟨hr.1,hr.2.trans hη'⟩).2.2.2
      exact ⟨H.1.le,H.2.1⟩
  have hGraph (r : ℝ) (hr : r∈Icc 0 η₀) :
      cauchyPhaseTipPoint z (-σ) x₀ r=d8PhaseGraphPoint χ (σ*b-σ*r) := by
    have H : x r=χ (σ*b-σ*r) := (hx r ⟨hr.1,hr.2.trans hη'⟩).1
    apply Complex.ext
    · change z.re+(x r-a)=χ (σ*b-σ*r)
      rw [hzR,H]
      ring
    · change z.im+(-σ)*r=σ*b-σ*r
      rw [hzI]
      ring
  obtain ⟨r,hr,_,_,hc,hUnique⟩ := D.circle_intersection hIn z hρ hρη
  let w := cauchyPhaseTipPoint z (-σ) x₀ r
  have hw : w∈curvedCut b χ := by
    change cauchyPhaseTipPoint z (-σ) x₀ r∈curvedCut b χ
    rw [hGraph r hr]
    change (σ*b-σ*r)∈Icc (-b) b ∧ χ (σ*b-σ*r)=χ (σ*b-σ*r)
    refine ⟨⟨?_,?_⟩,rfl⟩ <;>
      rcases hσ with H|H <;> rw [H] <;> nlinarith only [hr.1,hr.2,hηb,hη₀.le]
  have hContact : w∈curvedCut b χ ∩ {v : ℂ | ‖v-z‖=ρ} := ⟨hw,hc⟩
  refine ⟨w,Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    have hyCut : y.im∈Icc (-b) b ∧ y.re=χ y.im := hy.1
    have hyCircle : ‖y-z‖=ρ := hy.2
    let s := b-σ*y.im
    have hs₀ : 0≤s := by
      dsimp [s]
      rcases hσ with H|H <;> rw [H] <;> nlinarith only [hyCut.1.1,hyCut.1.2]
    have hsAbs : |y.im-σ*b|=s := by
      rcases hσ with H|H
      · simp only [s,H,one_mul]
        rw [abs_of_nonpos (sub_nonpos.mpr hyCut.1.2)]
        ring
      · simp only [s,H,neg_one_mul,sub_neg_eq_add]
        rw [abs_of_nonneg (by linarith only [hyCut.1.1] : 0≤y.im+b)]
        ring
    have hsρ := Complex.abs_im_le_norm (y-z)
    rw [Complex.sub_im,hzI,hsAbs,hyCircle] at hsρ
    have hs : s∈Icc 0 η₀ := ⟨hs₀,hsρ.trans hρη⟩
    have hsHeight : σ*b-σ*s=y.im := by
      dsimp [s]
      rcases hσ with H|H <;> rw [H] <;> ring
    have hEq : cauchyPhaseTipPoint z (-σ) x₀ s=y := by
      rw [hGraph s hs,hsHeight]
      exact Complex.ext hyCut.2.symm rfl
    have hsr : s=r := hUnique s hs (by rw [hEq,hyCircle])
    exact mem_singleton_iff.mpr (by rw [←hEq,hsr])
  · intro y hy
    rw [mem_singleton_iff.mp hy]
    exact hContact

/-- The physical cut excludes only finitely many open-circle angle
coordinates, with the same uniform choice on both endpoint disks. -/
theorem exists_actual_cut_circle_finite_angles (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ (P : PhaseParameterVector) (X : ℝ), P∈saddleParamDomain C E →
      RightAnchor C E X →
      ∀ (tip : Bool) (ρ : ℝ), 0<ρ → ρ≤η →
        let χ := closedZeroCoordinate (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X
        let z := d8CircleCenter (P 0) (P 1) tip
        (Ico 0 (2*Real.pi) ∩ (cauchyCirclePoint z (d8CircleRadial tip) ρ) ⁻¹'
          (curvedCut (P 1) χ)).Finite := by
  obtain ⟨η,hη,hK⟩ := exists_actual_cut_circle_singleton C E hE
  refine ⟨η,hη,?_⟩
  intro P X hP hX tip ρ hρ hρη χ z
  obtain ⟨w,hw⟩ := hK P X hP hX tip ρ hρ hρη
  apply cauchyCircle_finite_contact_angles (d8CircleRadial_unit tip) hρ
  rw [hw]
  exact finite_singleton w

end

#print axioms Nuttall.DeficitI.exists_actual_cut_circle_singleton
#print axioms Nuttall.DeficitI.exists_actual_cut_circle_finite_angles

end Nuttall.DeficitI
