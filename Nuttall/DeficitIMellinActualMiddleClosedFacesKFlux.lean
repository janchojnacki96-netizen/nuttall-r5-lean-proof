import Nuttall.DeficitIActualKExteriorCommonOrdinaryH
import Nuttall.DeficitIPhysicalHomogeneousY2RegularCutOrdinary
import Nuttall.DeficitICauchyPhysicalTrimmedFaceCompletion

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot CurvedQuarterRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 1300000 in
/-- At the shared auxiliary K wall the completions of the two
actual middle lenses have the same value, hence identical signed-upward
Cauchy flux. This cancels K, not either of the two true D lips.
Their exterior neighboring banks are not included in this result. -/
theorem actual_mellin_middle_closed_faces_cancel_K_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr ρ L η B Gcap α β : ℝ} {χ χ₂ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hαβ : α<β)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (hLeft : ∀ y∈Icc α β, a≤χ y-ρ)
    (hχm : Measurable χ)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let SL := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (χ z.im-ρ) (χ z.im)}
    let SR := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (χ z.im) (χ z.im+ρ)}
    let H := fun side z => physicalMellinLensRow (some side) q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let AL := extendFrom SL (fun z => H true z j)
      let AR := extendFrom SR (fun z => H false z j)
      (∀ y∈Icc α β, AL (cartPoint (χ y) y)=AR (cartPoint (χ y) y)) ∧
      ∀ w : ℂ,
        graphUpward (fun z => AL z/(z-w)) α β χ (deriv χ)=
          graphUpward (fun z => AR z/(z-w)) α β χ (deriv χ) := by
  intro ε d ell SL SR H hdEq hClearA hCal hg j AL AR
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hBand : Icc α β ⊆ Ioo (-b) b := by
    intro y hy
    have Hy := hY hy
    exact ⟨by linarith only [Hy.1,hρ],by linarith only [Hy.2,hρ]⟩
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := (HS.graph.graph_value y hy).1
  have hC : ContinuousOn χ (Icc α β) := hχ.mono (hBand.trans Ioo_subset_Icc_self)
  have hSL : SL⊆betweenCuts a b χ := by
    intro z hz
    have h := Ioo_subset_Icc_self hz.1
    exact ⟨hBand h,(hLeft _ h).trans_lt hz.2.1,hz.2.2⟩
  have hSR : SR⊆rightPatch a b χ := by
    intro z hz
    have h := hBand (Ioo_subset_Icc_self hz.1)
    exact ⟨h,(hRight _ h).trans hz.2.1,hz.2.1⟩
  have hSame (y : ℝ) (hy : y∈Icc α β) : AL (cartPoint (χ y) y)=AR (cartPoint (χ y) y) := by
    let k := cartPoint (χ y) y
    let xL : Fin 2→ℝ→ℝ := ![fun y=>χ y-ρ,χ]
    let xR : Fin 2→ℝ→ℝ := ![χ,fun y=>χ y+ρ]
    have hWL : ∀ t∈Icc α β, xL (0:Fin 1).castSucc t < xL (0:Fin 1).succ t := by
      intro t _
      exact sub_lt_self (χ t) hρ
    have hWR : ∀ t∈Icc α β, xR (0:Fin 1).castSucc t < xR (0:Fin 1).succ t := by
      intro t _
      exact lt_add_of_pos_right (χ t) hρ
    have hInsideL : k∈physicalClosedHorizontalStripFace xL α β (0:Fin 1) := by
      change k.im∈Icc α β ∧ k.re∈Icc (χ k.im-ρ) (χ k.im)
      simpa only [k,cartPoint_im,cartPoint_re] using
        And.intro hy (show χ y ∈ Icc (χ y-ρ) (χ y) from ⟨(sub_lt_self _ hρ).le,le_rfl⟩)
    have hInsideR : k∈physicalClosedHorizontalStripFace xR α β (0:Fin 1) := by
      change k.im∈Icc α β ∧ k.re∈Icc (χ k.im) (χ k.im+ρ)
      simpa only [k,cartPoint_im,cartPoint_re] using
        And.intro hy (show χ y ∈ Icc (χ y) (χ y+ρ) from ⟨le_rfl,(lt_add_of_pos_right _ hρ).le⟩)
    have hClL : k∈closure SL :=
      physical_closed_band_face_subset_closure xL hαβ (0:Fin 1) (hC.sub continuousOn_const)
        hC hWL hInsideL
    have hClR : k∈closure SR :=
      physical_closed_band_face_subset_closure xR hαβ (0:Fin 1) hC (hC.add continuousOn_const)
        hWR hInsideR
    have hy' := hBand hy
    have hClearK := hClearA.trans_lt (mul_lt_mul_of_pos_left (hRight y hy') hd)
    obtain ⟨Yplus,hP,hM⟩ := physical_homogeneousY₂_regular_cut_ordinary_limits
      hq c τ hX hb hy' hχm hχ hEnds hχ₁ hχ₁C hχ₂ hClearK hg
    obtain ⟨H₀,hp,hm⟩ := actual_K_exterior_common_ordinary_H hq τ hX c HS
      hu hh hb ha hb₂ hDegree hRight hy' Yplus hdEq hClearA hCal hP hM
    have tl : Tendsto (fun z => H true z j) (𝓝[SL] k) (𝓝 (H₀ j)) :=
      ((tendsto_pi_nhds.mp hp) j).mono_left (nhdsWithin_mono _ hSL)
    have tr : Tendsto (fun z => H false z j) (𝓝[SR] k) (𝓝 (H₀ j)) :=
      ((tendsto_pi_nhds.mp hm) j).mono_left (nhdsWithin_mono _ hSR)
    exact (extendFrom_eq hClL tl).trans (extendFrom_eq hClR tr).symm
  refine ⟨hSame,?_⟩
  intro w
  unfold graphUpward
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hαβ.le] at hy
  have h := hSame y hy
  have h' : AL ((χ y:ℂ)+(y:ℂ)*I)=AR ((χ y:ℂ)+(y:ℂ)*I) := by
    simpa only [cartPoint,mul_comm I] using h
  let z := (χ y:ℂ)+(y:ℂ)*I
  change (((deriv χ y:ℝ):ℂ)+I)*(AL z/(z-w)) =
    (((deriv χ y:ℝ):ℂ)+I)*(AR z/(z-w))
  change AL z=AR z at h'
  rw [h']

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_middle_closed_faces_cancel_K_flux
