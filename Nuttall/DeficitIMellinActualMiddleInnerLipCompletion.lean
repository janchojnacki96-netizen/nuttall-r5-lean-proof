import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitICauchyPhysicalTrimmedFaceCompletion

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot CurvedQuarterRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 1200000 in
/-- Along each true middle lip, the completed INNER face has the
same literal value as its fixed-label open row continued off the
original source. This connects the CCW lens face flux to the true
native additive jump, not to an arbitrarily assigned bank. -/
theorem actual_mellin_middle_inner_completed_lip_matches_raw
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hαβ : α<β)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (hLeft : ∀ y∈Icc α β, a≤χ y-ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell : ℂ) (leftLip : Bool) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let lip := fun y => if leftLip then χ y-ρ else χ y+ρ
    let lo := fun y => if leftLip then χ y-ρ else χ y
    let hi := fun y => if leftLip then χ y else χ y+ρ
    let S := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (lo z.im) (hi z.im)}
    let H := fun z => physicalMellinLensRow (some leftLip) q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let A := extendFrom S (fun z => H z j)
      (∀ y∈Icc α β, A (cartPoint (lip y) y)=H (cartPoint (lip y) y) j) ∧
      ∀ w : ℂ,
        graphUpward (fun z => A z/(z-w)) α β lip (deriv χ)=
          graphUpward (fun z => H z j/(z-w)) α β lip (deriv χ) := by
  intro ε d lip lo hi S H hdEq hClearA hg j A
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hBand : Icc α β⊆Ioo (-b) b := by
    intro y hy
    have T := hY hy
    exact ⟨by linarith only [T.1,hρ],by linarith only [T.2,hρ]⟩
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := (HS.graph.graph_value y hy).1
  have hC := hχ.mono (hBand.trans Ioo_subset_Icc_self)
  let x : Fin 2→ℝ→ℝ := ![lo,hi]
  have hCL : ContinuousOn (x (0:Fin 1).castSucc) (Icc α β) := by
    cases leftLip
    · exact hC
    · exact hC.sub continuousOn_const
  have hCR : ContinuousOn (x (0:Fin 1).succ) (Icc α β) := by
    cases leftLip
    · exact hC.add continuousOn_const
    · exact hC
  have hWd : ∀ y∈Icc α β, x (0:Fin 1).castSucc y < x (0:Fin 1).succ y := by
    intro y _
    cases leftLip
    · exact lt_add_of_pos_right _ hρ
    · exact sub_lt_self _ hρ
  have hCh : ∀ y∈Icc α β, A (cartPoint (lip y) y)=H (cartPoint (lip y) y) j := by
    intro y hy
    let z := cartPoint (lip y) y
    have hzr : z.re=lip y := cartPoint_re _ _
    have hzi : z.im=y := cartPoint_im _ _
    have hz : z∈physicalClosedHorizontalStripFace x α β (0:Fin 1) := by
      change z.im∈Icc α β ∧ z.re∈Icc (lo z.im) (hi z.im)
      rw [hzr,hzi]
      refine ⟨hy,?_⟩
      cases leftLip
      · exact ⟨(lt_add_of_pos_right _ hρ).le,le_rfl⟩
      · exact ⟨le_rfl,(sub_lt_self _ hρ).le⟩
    have hClo : z∈closure S :=
      physical_closed_band_face_subset_closure x hαβ (0:Fin 1) hCL hCR hWd hz
    have hNe : z.re≠χ z.im := by
      rw [hzr,hzi]
      cases leftLip
      · exact (lt_add_of_pos_right _ hρ).ne'
      · exact (sub_lt_self _ hρ).ne
    have hCut : z∉curvedCut b χ := fun T => hNe T.2
    have hOff : z∉range (physicalMomentPoint a b χ) := by
      rw [physicalMomentPoint_range_eq hEnds]
      rintro (T|T)
      · exact hCut T
      · have h := T.2
        rw [hzi] at h
        rcases h with h|h
        · exact (not_le_of_gt (hBand hy).1) h
        · exact (not_le_of_gt (hBand hy).2) h
    have hRe : a≤z.re := by
      rw [hzr]
      cases leftLip
      · exact (hRight _ (hBand hy)).le.trans (le_add_of_nonneg_right hρ.le)
      · exact hLeft y hy
    have hH : ContinuousAt H z :=
      actual_mellin_outer_lip_fixed_label_H_continuousAt hq c τ hX ell (some leftLip)
        hu hh hb hρ.le ha hb₂ hDegree hχ hEnds hRight hCut hOff HT HS hdEq hClearA
        (hClearA.trans (mul_le_mul_of_nonneg_left hRe hd.le)) hg
    have hHj : ContinuousAt (fun z => H z j) z :=
      (continuous_apply j).continuousAt.comp hH
    exact extendFrom_eq hClo hHj.continuousWithinAt
  refine ⟨hCh,?_⟩
  intro w
  unfold graphUpward
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hαβ.le] at hy
  let z := (lip y:ℂ)+(y:ℂ)*I
  have E : A z=H z j := by simpa only [z,cartPoint,mul_comm I] using hCh y hy
  change (((deriv χ y:ℝ):ℂ)+I)*(A z/(z-w)) =
    (((deriv χ y:ℝ):ℂ)+I)*(H z j/(z-w))
  rw [E]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_middle_inner_completed_lip_matches_raw
