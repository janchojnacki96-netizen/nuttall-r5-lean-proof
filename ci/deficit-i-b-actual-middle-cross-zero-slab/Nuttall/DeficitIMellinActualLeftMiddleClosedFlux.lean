import Nuttall.DeficitIMellinActualLeftMiddleTrimmedFaceBanks
import Nuttall.DeficitIPhysicalHomogeneousY2RegularCutOrdinary
import Nuttall.DeficitICauchyPhysicalTrimmedFaceCompletion

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot CurvedQuarterRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1800000 in
/-- Exact weighted CCW flux on the true left middle strip. The
regular K detour supplies the true same-c Y₂ traces; the fixed
physical branch agrees with its own closed completion. Neither a
global H selector nor any event-level limit is used here. -/
theorem actual_mellin_left_middle_closed_face_flux_across_real
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β : ℝ} {χ χ₂ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hαβ : α<β)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (hLeft : ∀ y∈Icc α β, a≤χ y-ρ)
    (hχm : Measurable χ)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (w : ℂ) (hwα : w.im≠α) (hwβ : w.im≠β)
    (hwL : w.re≠χ w.im-ρ) (hwR : w.re≠χ w.im) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let S := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (χ z.im-ρ) (χ z.im)}
    let F := fun z => physicalMellinLensRow (some true) q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let f := fun z : ℂ => extendFrom S (fun u => F u j) z/(z-w)
      let L := fun y => χ y-ρ
      let flux := graphHorizontal f α (L α) (χ α) - graphHorizontal f β (L β) (χ β) +
        graphUpward f α β χ (deriv χ) - graphUpward f α β L (deriv χ)
      (w∈S → flux=(2*(Real.pi:ℂ)*I)*F w j) ∧ (w∉S → flux=0) := by
  intro ε d ell S F hdEq hClearA hCal hg j f Ledge flux
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hY' : Icc α β⊆Ioo (-b) b := by
    intro y hy
    have H := hY hy
    exact ⟨by linarith only [H.1,hρ],by linarith only [H.2,hρ]⟩
  have hK : ∀ y∈Icc α β, let k := cartPoint (χ y) y
      let Y := fun w : ℂ => physicalHomogeneousY c a b χ q τ d w 1
      let ω := scaledMellinWeight q τ d
      ∃ Yplus : ℂ, Tendsto Y (𝓝[betweenCuts a b χ] k) (𝓝 Yplus) ∧
        Tendsto Y (𝓝[rightPatch a b χ] k) (𝓝 (Yplus-(kernelPolynomial c).eval k*ω k)) := by
    intro y hy
    have hJ := hY' hy
    have hClearK : 128<d*χ y := hClearA.trans_lt
      (mul_lt_mul_of_pos_left (HS.graph.graph_value y hJ).1 hd)
    exact physical_homogeneousY₂_regular_cut_ordinary_limits hq c τ hX hb hJ hχm
      HS.graph.graph_cont ⟨HS.graph.left_end,HS.graph.right_end⟩ hχ₁ hχ₁C hχ₂ hClearK hg
  obtain ⟨hF,hBank⟩ := actual_mellin_left_middle_face_analytic_and_ordinary_banks_across_real
    hq τ hX c hu hh hb hρ ha hb₂ hDegree hY hLeft HT HS hdEq hClearA hCal hg hK
  let x : Fin 2→ℝ→ℝ := ![Ledge,χ]
  let A : ℂ→ℂ := extendFrom S (fun z => F z j)
  have hS (i : Fin 1) : physicalHorizontalStripFace x α β i=S := by
    have h : i=0 := Subsingleton.elim _ _
    subst i
    rfl
  have hOrder : ∀ y∈Icc α β, StrictMono (fun e : Fin 2 => x e y) := by
    intro y hy e₁ e₂ he
    fin_cases e₁ <;> fin_cases e₂
    · exact (lt_irrefl _ he).elim
    · change χ y-ρ<χ y
      exact sub_lt_self _ hρ
    · change (1:ℕ)<0 at he
      omega
    · exact (lt_irrefl _ he).elim
  have hDl : ∀ e y, y∈Icc α β → HasDerivAt (x e) (deriv χ y) y := by
    intro e y hy
    fin_cases e
    · exact (hχ₁ y (hY' hy)).sub_const ρ
    · exact hχ₁ y (hY' hy)
  have hC (e : Fin 2) : ContinuousOn (x e) (Icc α β) :=
    fun y hy => (hDl e y hy).continuousAt.continuousWithinAt
  have hWidth : ∀ y∈Icc α β, x (0:Fin 1).castSucc y<x (0:Fin 1).succ y := by
    intro y hy
    change χ y-ρ<χ y
    exact sub_lt_self _ hρ
  have hClose (i : Fin 1) : ContinuousOn A (physicalClosedHorizontalStripFace x α β i) ∧
      EqOn A (fun z => F z j) S := by
    have h : i=0 := Subsingleton.elim _ _
    subst i
    have hF₀ : ContinuousOn (fun z => F z j) (physicalHorizontalStripFace x α β 0) := by
      rw [hS]
      exact (hF j).continuousOn
    have hTr₀ : ∀ z∈physicalClosedHorizontalStripFace x α β (0:Fin 1),
        ∃ v, Tendsto (fun u => F u j) (𝓝[physicalHorizontalStripFace x α β 0] z) (𝓝 v) := by
      intro z hz
      rw [hS]
      exact hBank j z hz
    simpa only [hS,A] using physical_closed_band_face_continuous_completion x hαβ 0
      (hC _) (hC _) hWidth (fun z => F z j) hF₀ hTr₀
  have hDiff (i : Fin 1) : DifferentiableOn ℂ A (physicalHorizontalStripFace x α β i) := by
    rw [hS]
    exact (hF j).differentiableOn.congr (hClose i).2
  have hEdge (e : Fin 2) : w.re≠x e w.im := by
    fin_cases e
    · exact hwL
    · exact hwR
  have H := physical_closed_height_band_face_weighted_flux hαβ.le x (fun _ => deriv χ)
    (fun _ => χ₂) (fun _ => A) w hDl (fun _ => hχ₁C.mono hY')
    (fun _ y hy => hχ₂ y (hY' (Ioo_subset_Icc_self hy))) hOrder
    (fun i => (hClose i).1) hDiff hwβ hwα hEdge (0:Fin 1)
  constructor
  · intro hw
    have hw' : w∈physicalHorizontalStripFace x α β (0:Fin 1) := by rwa [hS]
    have hV := H.1 hw'
    change flux=(2*(Real.pi:ℂ)*I)*A w at hV
    rw [(hClose (0:Fin 1)).2 hw] at hV
    exact hV
  · intro hw
    have hw' : w∉physicalHorizontalStripFace x α β (0:Fin 1) := by rwa [hS]
    exact H.2 hw'


set_option maxHeartbeats 2100000 in
/-- Legacy nonreal-domain specialization. -/
theorem actual_mellin_left_middle_closed_face_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β : ℝ} {χ χ₂ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hαβ : α<β)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ)) (hIm : (0:ℝ)∉Icc α β)
    (hLeft : ∀ y∈Icc α β, a≤χ y-ρ)
    (hχm : Measurable χ)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (w : ℂ) (hwα : w.im≠α) (hwβ : w.im≠β)
    (hwL : w.re≠χ w.im-ρ) (hwR : w.re≠χ w.im) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let S := {z : ℂ | z.im∈Ioo α β ∧ z.re∈Ioo (χ z.im-ρ) (χ z.im)}
    let F := fun z => physicalMellinLensRow (some true) q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      let f := fun z : ℂ => extendFrom S (fun u => F u j) z/(z-w)
      let L := fun y => χ y-ρ
      let flux := graphHorizontal f α (L α) (χ α) - graphHorizontal f β (L β) (χ β) +
        graphUpward f α β χ (deriv χ) - graphUpward f α β L (deriv χ)
      (w∈S → flux=(2*(Real.pi:ℂ)*I)*F w j) ∧ (w∉S → flux=0) := by
  exact actual_mellin_left_middle_closed_face_flux_across_real hq τ hX c hu hh hb hρ hαβ ha hb₂ hDegree hY hLeft hχm hχ₁ hχ₁C hχ₂ HT HS w hwα hwβ hwL hwR

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_left_middle_closed_face_flux
#print axioms Nuttall.DeficitI.actual_mellin_left_middle_closed_face_flux_across_real
