import Nuttall.DeficitIMellinActualExteriorTurnHorizontalExcision

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory Metric HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 1300000 in
/-- At an actual ordinary exterior turn point z₀, the moving
shrinking event cap vanishes. A compact enclosing box is produced
from the open physical clearances, not given as a new receipt.
The case of a physical circle contact is intentionally separate:
here z₀ strictly misses both endpoint disks. -/
theorem actual_mellin_exterior_turn_point_local_excision
    {ι : Type*} {l : Filter ι}
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w z₀ : ℂ) (σ : ι→ℂ→Option Bool)
    (hw : z₀≠w) (hOff : z₀∉range (physicalMomentPoint a b χ))
    (hUpper : z₀∉closedBall (cartPoint a b) ρ)
    (hLower : z₀∉closedBall (cartPoint a (-b)) ρ)
    {xL xR y : ι→ℝ}
    (hL : Tendsto xL l (𝓝 z₀.re)) (hR : Tendsto xR l (𝓝 z₀.re))
    (hy : Tendsto y l (𝓝 z₀.im)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun r z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → 128<d*z₀.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      Tendsto (fun i => graphHorizontal (fun z => H (σ i z) z j/(z-w)) (y i) (xL i) (xR i))
        l (𝓝 0) := by
  intro ε d H hdEq hClearA hClear hg j
  let O₁ : Set ℂ := {z | 128<d*z.re}
  let O₂ : Set ℂ := (range (physicalMomentPoint a b χ))ᶜ
  let O₃ : Set ℂ := ({w}:Set ℂ)ᶜ
  let O₄ : Set ℂ := (closedBall (cartPoint a b) ρ)ᶜ
  let O₅ : Set ℂ := (closedBall (cartPoint a (-b)) ρ)ᶜ
  let O := O₁ ∩ O₂ ∩ O₃ ∩ O₄ ∩ O₅
  have hopen₁ : IsOpen O₁ := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  have hopen₂ : IsOpen O₂ :=
    (physicalMomentPoint_isClosed_range HS.graph.graph_cont
      ⟨HS.graph.left_end,HS.graph.right_end⟩).isOpen_compl
  have hopen₃ : IsOpen O₃ := isClosed_singleton.isOpen_compl
  have hopen₄ : IsOpen O₄ := isClosed_closedBall.isOpen_compl
  have hopen₅ : IsOpen O₅ := isClosed_closedBall.isOpen_compl
  have hz₀ : z₀∈O :=
    ⟨⟨⟨⟨hClear,hOff⟩,by simpa only [O₃,mem_compl_iff,mem_singleton_iff] using hw⟩,hUpper⟩,hLower⟩
  have hOpen : IsOpen O := (((hopen₁.inter hopen₂).inter hopen₃).inter hopen₄).inter hopen₅
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hz₀)
  let Q := closedBall z₀ (r/2)
  have hQO : Q⊆O := by
    intro z hz
    apply hB
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith))
  have hQoff : ∀ z∈Q, z∉range (physicalMomentPoint a b χ) := fun z hz => (hQO hz).1.1.1.2
  have hQw : w∉Q := by
    intro e
    exact (hQO e).1.1.2 (mem_singleton _)
  have hQclear : ∀ z∈Q, 128≤d*z.re := fun z hz => (hQO hz).1.1.1.1.le
  have hL' : ∀ᶠ i in l, xL i∈Ioo (z₀.re-r/4) (z₀.re+r/4) :=
    hL.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hR' : ∀ᶠ i in l, xR i∈Ioo (z₀.re-r/4) (z₀.re+r/4) :=
    hR.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hy' : ∀ᶠ i in l, y i∈Ioo (z₀.im-r/4) (z₀.im+r/4) :=
    hy.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hFit : ∀ᶠ i in l, ∀ x∈uIoc (xL i) (xR i), (x:ℂ)+(y i:ℂ)*I∈Q := by
    filter_upwards [hL',hR',hy'] with i hLi hRi hyi
    intro x hx
    have hx' := uIcc_subset_Icc (Ioo_subset_Icc_self hLi) (Ioo_subset_Icc_self hRi)
      (uIoc_subset_uIcc hx)
    have hdx : |x-z₀.re|≤r/4 := abs_le.mpr ⟨by linarith only [hx'.1],by linarith only [hx'.2]⟩
    have hdy : |y i-z₀.im|≤r/4 := abs_le.mpr ⟨by linarith only [hyi.1],by linarith only [hyi.2]⟩
    have he : (x:ℂ)+(y i:ℂ)*I-z₀ =
        ((x-z₀.re:ℝ):ℂ)+((y i-z₀.im:ℝ):ℂ)*I := by
      push_cast
      linear_combination Complex.re_add_im z₀
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm,he]
    exact (norm_add_le _ _).trans (by
      simpa only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one]
        using (show |x-z₀.re|+|y i-z₀.im|≤r/2 by linarith only [hdx,hdy]))
  exact actual_mellin_exterior_turn_shrinking_horizontal_flux hq τ hX c hu hh hb hρ
    ha hb₂ hDegree HT HS ell w σ (isCompact_closedBall z₀ (r/2)) hQw hQoff hL hR hFit hdEq hClearA
    hQclear hg j

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_exterior_turn_point_local_excision
