import Nuttall.DeficitIAnalyticConjReflection
import Nuttall.DeficitIPhysicalLowerDiskLensExterior
import Nuttall.DeficitIPhysicalLowerRegularExteriorHReflection
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Set Filter Metric TruncatedDeformation HomogeneousRow CurvedRoot
open LowerEndpointGraph PhysicalPhaseAdapter OuterLog Airy Airy.Saddle
open scoped ComplexConjugate Topology Matrix
noncomputable section

set_option maxHeartbeats 1600000 in
theorem physical_lower_regular_H_of_upper_exterior_completion
    {n q : ℕ} (c : Fin n → ℂ) {a b u h R lam eps τ d t : ℝ}
    {χ : ℝ → ℝ} {Ll : ℂ → ℂ}
    (P : ℂ → Mat) (hu : 0 < u) (hb : 0 < b) (ht : 0 < t)
    (hχ : ∀ y ∈ Ioo (-b) b, χ (-y) = χ y)
    (hχd : ∀ y ∈ Ioo (-b) b, DifferentiableAt ℝ χ y)
    (hd : 0 < d) (hClear : 128 < d*a) (p : ℤ) (hq : (q:ℝ)*lam = (p:ℝ))
    (hLl : ContinuousAt Ll (cartPoint a (-b-t)-cartPoint a (-b)))
    (hLre : 0 < (Ll (cartPoint a (-b-t)-cartPoint a (-b))).re)
    (hdet : ∀ᶠ z in 𝓝 (cartPoint a (b+t)), (P z).det ≠ 0) :
    let G := fun z => localG u h R lam eps z (rootSheet a u z (curvedRoot a b χ z))
    let Φ := fun z => phaseWithRoot a u h R lam eps z (curvedRoot a b χ z)
    let f := fun z => Complex.exp (weightLog d z)
    let ell := upperVerticalGConstant a u h R lam eps
    let YU := physicalHomogeneousY (fun j => conj (c j)) a b χ q τ d
    let YL := physicalHomogeneousY c a b χ q τ d
    let coeff := fun z => d7ExitCoefficient (f z) (Φ z) (q:ℝ)
    let Uraw := fun z => Matrix.replicateRow (Fin 1)
      (physicalYUSRow none q ell (G z) (f z) (Φ z) (YU z 0) (YU z 1)) *
      (d7ShiftExit (decide (z.re<a)) (P z) (coeff z))⁻¹
    let Vraw := fun z => Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalLowerDiskLensRegion (Ll (z-cartPoint a (-b))))
        q ell (G z) (f z) (Φ z) (YL z 0) (YL z 1)) *
        (physicalLowerRegularExitP a P coeff z)⁻¹
    (∃ ρ > 0, ∃ HU : ℂ → Matrix (Fin 1) (Fin 2) ℂ,
      ContinuousOn HU (ball (cartPoint a (b+t)) ρ) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z => HU z i j) (ball (cartPoint a (b+t)) ρ)) ∧
      EqOn HU Uraw (ball (cartPoint a (b+t)) ρ ∩ {z : ℂ | z.re ≠ a})) →
    ∃ σ > 0, ∃ HL : ℂ → Matrix (Fin 1) (Fin 2) ℂ,
      ContinuousOn HL (ball (cartPoint a (-b-t)) σ) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z => HL z i j) (ball (cartPoint a (-b-t)) σ)) ∧
      EqOn HL Vraw (ball (cartPoint a (-b-t)) σ ∩ {z : ℂ | z.re ≠ a}) := by
  intro G Φ f ell YU YL coeff Uraw Vraw hUpper
  obtain ⟨ρ,hρ,HU,hcont,hana,hagree⟩ := hUpper
  obtain ⟨δ,hδ,hgeo⟩ := physicalLowerDiskLens_regular_exterior_ball ht hClear hLl hLre
  obtain ⟨η,hη,hD⟩ := Metric.eventually_nhds_iff_ball.mp hdet
  let σ := min ρ (min δ η)
  have hσ : 0 < σ := lt_min hρ (lt_min hδ hη)
  let U := cartPoint a (b+t)
  let V := cartPoint a (-b-t)
  have hVU : conj V = U := by
    apply Complex.ext <;> simp [V,U,cartPoint_re,cartPoint_im] <;> ring
  have hDist (z : ℂ) : dist (conj z) U = dist z V := by
    rw [← hVU,dist_eq_norm,dist_eq_norm,← map_sub,Complex.norm_conj]
  have hmap (z : ℂ) (hz : z ∈ ball V σ) : conj z ∈ ball U ρ := by
    rw [mem_ball,hDist]
    exact (mem_ball.mp hz).trans_le (min_le_left _ _)
  let k := (-1:ℂ)^p
  let HL := fun z : ℂ => k • (HU (conj z)).map conj
  have hentry (i : Fin 1) (j : Fin 2) (z : ℂ) :
      HL z i j = k*conj (HU (conj z) i j) := rfl
  refine ⟨σ,hσ,HL,?_,?_,?_⟩
  · apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    simp only [hentry]
    have hUentry : ContinuousOn (fun z => HU z i j) (ball U ρ) :=
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hcont)
    exact continuousOn_const.mul
      (Complex.continuous_conj.comp_continuousOn
        (hUentry.comp Complex.continuous_conj.continuousOn hmap))
  · intro i j z hz
    have h : AnalyticAt ℂ (fun w => conj (HU (conj w) i j)) z :=
      analyticOnNhd_conj_reflected (f := fun w => HU w i j) isOpen_ball (hana i j)
        z (hmap z hz)
    change AnalyticAt ℂ (fun w => k*conj (HU (conj w) i j)) z
    exact analyticAt_const.mul h
  · intro z hz
    have hzδ : z ∈ ball V δ :=
      ball_subset_ball ((min_le_right ρ (min δ η)).trans (min_le_left δ η)) hz.1
    have hzη : conj z ∈ ball U η := by
      rw [mem_ball,hDist]
      exact (mem_ball.mp hz.1).trans_le
        ((min_le_right ρ (min δ η)).trans (min_le_right δ η))
    obtain ⟨hbelow,hclear,hlens⟩ := hgeo z hzδ
    have hzw : b < (conj z).im := by
      rw [Complex.conj_im]
      linarith only [hbelow]
    have hdw : 128 ≤ d*(conj z).re := by simpa only [Complex.conj_re] using hclear.le
    have hz' : z.re ≠ a := hz.2
    have hcz' : conj z ∈ {w : ℂ | w.re ≠ a} := by
      change (conj z).re ≠ a
      simpa only [Complex.conj_re] using hz'
    have hUpperEq : HU (conj z) = Uraw (conj z) :=
      hagree ⟨hmap z hz.1, hcz'⟩
    have H := physicalLowerRegularExteriorH_height_reflection
      (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (eps:=eps) (τ:=τ) (d:=d)
      (χ:=χ) (w:=conj z) hu hb hzw hχ hχd hd hdw p hq (fun j => conj (c j)) P (hD _ hzη)
    dsimp only at H
    simp only [Complex.conj_conj] at H
    change HL z = Vraw z
    have hV : Vraw z = k • (Uraw (conj z)).map conj := by
      dsimp only [Vraw]
      rw [hlens]
      exact H
    rw [hV]
    change k • (HU (conj z)).map conj = _
    rw [hUpperEq]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_lower_regular_H_of_upper_exterior_completion
