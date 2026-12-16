import Nuttall.DeficitIIFirstModeShortVerticalBanks

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation
open HomogeneousRow CurvedRoot LowerEndpointGraph PhysicalPhaseAdapter JumpAlgebra SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Raw normalized row limits on both ordinary half-plane sides, without
matching the polynomial length to the phase degree. Applies also at the
circle attachment; no normalized jump formula is asserted here. -/
theorem firstMode_vertical_none_row_limits_independent_degree
    {q p : ℕ} {a b u h R lam d ε t Xr L η B K : ℝ} {ell : ℂ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ) (tip : Bool)
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d) U V W)
    (hu : 0<u) (hd : 0<d) (ht : 0<t)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c)) :
    let k := cartPoint a (if tip then b+t else -b-t)
    let S := firstModeLensRow none q p a b u h R lam d ε χ c ell
    ∃ Sp Sm : Row2,
      Tendsto S (𝓝[{z : ℂ | z.re<a}] k) (𝓝 Sp) ∧
      Tendsto S (𝓝[{z : ℂ | a<z.re}] k) (𝓝 Sm) := by
  intro k S
  have hb := HS.graph.height_pos
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hHeight : b<k.im ∨ k.im< -b := by
    change b<(cartPoint a
      (if tip then b+t else -b-t)).im ∨ _
    simp only [k,cartPoint_im]
    cases tip
    · right
      simp only [Bool.false_eq_true,if_false]
      linarith only [ht]
    · left
      simp only [if_true]
      linarith only [ht]

  have hIm : k.im≠0 := by
    intro he
    rcases hHeight with h | h <;>
      linarith only [h,he,hb]

  have hCut : k∉curvedCut b χ := by
    intro he
    rcases hHeight with h | h
    · exact h.not_ge he.1.2
    · exact h.not_ge he.1.1

  let P := kernelPolynomial c
  let Y₂ := firstModeY₂ q p a b d ε χ c

  obtain ⟨Yp,Ym,hYP,hYM,_⟩ :=
    firstMode_vertical_Y₂_ordinary_banks
      (q:=q) (t:=t) c tip hb hd ht
      HS.graph.graph_cont hEnds hI

  let T := curvedRoot a b χ

  let E := physicalMellinOuterExponential
    a b u h R lam ε (q:ℝ) χ ell

  have hG :=
    actual_curvedG_and_phase_analytic_nonreal_off_cut
      (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      hb hu HS.graph.graph_cont
      HS.graph.left_end HS.graph.right_end
      (fun y hy => (HS.graph.graph_value y hy).1)
      hCut hIm

  have hE : AnalyticAt ℂ E k := by
    change AnalyticAt ℂ
      (fun z => Complex.exp
        (((q:ℝ):ℂ)*
          (localG u h R lam ε z
            (rootSheet a u z (T z))-ell/2))) k

    exact
      (analyticAt_const.mul
        (hG.1.sub analyticAt_const)).cexp'

  have hE₀ : E k≠0 :=
    Complex.exp_ne_zero _

  let Sp : Row2 := ![P.eval k/E k,Yp*E k]
  let Sm : Row2 := ![P.eval k/E k,Ym*E k]

  have hRow :
      S=fun z => (![P.eval z/E z,Y₂ z*E z] : Row2) := by
    funext z
    simp only [S,firstModeLensRow,firstModeNormalizedRow,
      physicalSLensCoefficient,mul_zero,add_zero,P,E,Y₂]

  have hLimits {l : Filter ℂ} {Y₀ : ℂ}
      (hl : l≤𝓝 k)
      (hY : Tendsto Y₂ l (𝓝 Y₀)) :
      Tendsto S l
        (𝓝 (![P.eval k/E k,Y₀*E k] : Row2)) := by

    rw [hRow]
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact
        (P.continuous.continuousAt.tendsto.mono_left hl).div
          (hE.continuousAt.tendsto.mono_left hl) hE₀
    · exact hY.mul
        (hE.continuousAt.tendsto.mono_left hl)

  refine ⟨Sp,Sm,
    hLimits nhdsWithin_le_nhds hYP,
    hLimits nhdsWithin_le_nhds hYM⟩


end
end Nuttall.DeficitII
