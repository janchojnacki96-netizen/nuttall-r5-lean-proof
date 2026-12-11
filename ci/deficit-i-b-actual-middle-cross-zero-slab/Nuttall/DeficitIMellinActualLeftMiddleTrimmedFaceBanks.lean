import Nuttall.DeficitIMellinActualExteriorFixedHAnalyticRealSeam
import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitIActualKExteriorCommonOrdinaryH

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory Metric HomogeneousRow TruncatedDeformation CurvedRoot CurvedQuarterRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1400000 in
/-- The actual exterior LEFT middle lens face between the physical
middle lip χ−ρ and auxiliary K at χ, with heights trimmed away
from the two local disks and any artificial real cut. This produces
holomorphy and ordinary whole within-face bank limits for the fixed
literal left lens row, not a new global component claim. Only the
local physical Y₂ boundary values on K are receipts. The other lip
and both horizontal banks use the already verified exterior H. -/
theorem actual_mellin_left_middle_face_analytic_and_ordinary_banks_across_real
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (hLeft : ∀ y∈Icc α β, a≤χ y-ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let F := fun z => physicalMellinLensRow (some true) q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    let S := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (χ z.im-ρ) (χ z.im)}
    let C := {z : ℂ | z.im∈Icc α β ∧ z.re∈Icc (χ z.im-ρ) (χ z.im)}
    let Y := physicalHomogeneousY c a b χ q τ d
    let ω := scaledMellinWeight q τ d
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) ω) →
    (∀ y∈Icc α β, let k := cartPoint (χ y) y
      ∃ Yplus : ℂ, Tendsto (fun w=>Y w 1) (𝓝[betweenCuts a b χ] k) (𝓝 Yplus) ∧
        Tendsto (fun w=>Y w 1) (𝓝[rightPatch a b χ] k)
          (𝓝 (Yplus-(kernelPolynomial c).eval k*ω k))) →
    (∀ j : Fin 2, AnalyticOnNhd ℂ (fun z => F z j) S) ∧
      (∀ j : Fin 2, ∀ z∈C, ∃ v, Tendsto (fun u => F u j) (𝓝[S] z) (𝓝 v)) := by
  intro ε d ell F S C Y ω hdEq hClearA hCal hg hY2
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := (HS.graph.graph_value y hy).1
  have hH (y : ℝ) (hy : y∈Icc α β) : y∈Ioo (-b) b := by
    have H := hY hy
    exact ⟨by linarith only [H.1,hρ],by linarith only [H.2,hρ]⟩
  have hOff (z : ℂ) (hy : z.im∈Icc α β) (hz : z.re≠χ z.im) :
      z∉range (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq hEnds]
    rintro (h|h)
    · exact hz h.2
    · rcases h.2 with h | h
      · exact (not_le_of_gt (hH z.im hy).1) h
      · exact (not_le_of_gt (hH z.im hy).2) h
  have hSub : S⊆betweenCuts a b χ := by
    intro z hz
    have hy : z.im∈Icc α β := Ioo_subset_Icc_self hz.1
    exact ⟨hH z.im hy,(hLeft z.im hy).trans_lt hz.2.1,hz.2.2⟩
  constructor
  · intro j z hz
    have hy : z.im∈Icc α β := Ioo_subset_Icc_self hz.1
    have hRe : a<z.re := (hLeft z.im hy).trans_lt hz.2.1
    have hc : 128<d*z.re := hClearA.trans_lt (mul_lt_mul_of_pos_left hRe hd)
    exact actual_mellin_exterior_fixed_label_H_entry_analyticAt_off_source
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hρ.le hb hu hh ha hb₂ hDegree HT HS
      hχ hEnds hRight (hOff z hy hz.2.2.ne) (some true) ell hdEq hClearA hc hg j
  · intro j z hz
    by_cases hK : z.re=χ z.im
    · let y := z.im
      let k := cartPoint (χ y) y
      have he : z=k := by
        apply Complex.ext
        · simpa only [k,cartPoint_re] using hK
        · simp only [k,cartPoint_im,y]
      obtain ⟨Yplus,hP,hM⟩ := hY2 y hz.1
      obtain ⟨H₀,hp,_⟩ := actual_K_exterior_common_ordinary_H hq τ hX c HS
        hu hh hb ha hb₂ hDegree hRight (hH y hz.1) Yplus hdEq hClearA hCal hP hM
      refine ⟨H₀ j,?_⟩
      rw [he]
      exact ((tendsto_pi_nhds.mp hp) j).mono_left (nhdsWithin_mono _ hSub)
    · have hCut : z∉curvedCut b χ := fun H => hK H.2
      have hC : 128≤d*z.re :=
        hClearA.trans (mul_le_mul_of_nonneg_left ((hLeft z.im hz.1).trans hz.2.1) hd.le)
      have hF : ContinuousAt F z :=
        actual_mellin_outer_lip_fixed_label_H_continuousAt hq c τ hX ell (some true)
          hu hh hb hρ.le ha hb₂ hDegree hχ hEnds hRight hCut (hOff z hz.1 hK)
          HT HS hdEq hClearA hC hg
      refine ⟨F z j,?_⟩
      exact ((tendsto_pi_nhds.mp hF.tendsto) j).mono_left nhdsWithin_le_nhds


set_option maxHeartbeats 2100000 in
/-- Legacy nonreal-domain specialization. -/
theorem actual_mellin_left_middle_face_analytic_and_ordinary_banks
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ)) (hIm : (0:ℝ)∉Icc α β)
    (hLeft : ∀ y∈Icc α β, a≤χ y-ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let F := fun z => physicalMellinLensRow (some true) q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    let S := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (χ z.im-ρ) (χ z.im)}
    let C := {z : ℂ | z.im∈Icc α β ∧ z.re∈Icc (χ z.im-ρ) (χ z.im)}
    let Y := physicalHomogeneousY c a b χ q τ d
    let ω := scaledMellinWeight q τ d
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) ω) →
    (∀ y∈Icc α β, let k := cartPoint (χ y) y
      ∃ Yplus : ℂ, Tendsto (fun w=>Y w 1) (𝓝[betweenCuts a b χ] k) (𝓝 Yplus) ∧
        Tendsto (fun w=>Y w 1) (𝓝[rightPatch a b χ] k)
          (𝓝 (Yplus-(kernelPolynomial c).eval k*ω k))) →
    (∀ j : Fin 2, AnalyticOnNhd ℂ (fun z => F z j) S) ∧
      (∀ j : Fin 2, ∀ z∈C, ∃ v, Tendsto (fun u => F u j) (𝓝[S] z) (𝓝 v)) := by
  exact actual_mellin_left_middle_face_analytic_and_ordinary_banks_across_real hq τ hX c hu hh hb hρ ha hb₂ hDegree hY hLeft HT HS

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_left_middle_face_analytic_and_ordinary_banks
#print axioms Nuttall.DeficitI.actual_mellin_left_middle_face_analytic_and_ordinary_banks_across_real
