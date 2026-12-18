import Nuttall.DeficitIIFirstModeUpperCircleVerticalNodeEnvelope

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.HomogeneousRow

open scoped Topology

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform local envelope of the literal
    first-mode Y2 at the actual LOWER circle /
    outgoing-ray attachment.

    The original density, coefficients and
    upward source orientation are unchanged.

    Independent of B74. -/
theorem firstMode_lower_circle_vertical_node_envelope
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b d ε : ℝ}
    {χ : ℝ → ℝ}
    (c : Fin p → ℂ)
    (hb : 0<b)
    (hd : 0<d)
    (hTip : (G.E false).chart.tip=cartPoint a (-b))
    (hRad : (G.E false).ρ=ε^8)
    (hOut : (G.E false).o= -I)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c)) :

    let w₀ := (G.E false).outRay 0
    let γ := physicalMomentPoint a b χ
    let Y₂ := firstModeY₂ q p a b d ε χ c

    w₀∈range γ ∧

    ∃ M : ℝ, 0≤M ∧
      ∀ᶠ w in 𝓝 w₀,
        w∉range γ → ‖Y₂ w‖≤M := by

  classical
  intro w₀ γ Y₂

  have hρ : 0<ε^8 := by
    rw [←hRad]
    exact (G.E false).ρ_pos

  -- Literal lower attachment.

  have hw₀ : w₀=cartPoint a (-b-ε^8) := by
    change (G.E false).outRay 0=_
    unfold CauchyLensEndpointAssemblyData.outRay
      cauchyCircleOutRay
    rw [hTip,hRad,hOut]
    simp [cartPoint] <;> push_cast <;> ring

  have hBelow : -b-ε^8< -b := by
    linarith only [hρ]

  have hwIm : w₀.im= -b-ε^8 := by
    rw [hw₀,cartPoint_im]

  have hwRe : w₀.re=a := by
    rw [hw₀,cartPoint_re]

  -- Below the original lower tip, the source
  -- is exactly the vertical line Re w = a.

  have hSource
      (w : ℂ) (hY : w.im< -b) (hX : w.re=a) :
      w∈range γ := by

    refine ⟨w.im,?_⟩
    change physicalMomentPoint a b χ w.im=w

    have hn : w.im∉Ioo (-b) b :=
      fun hy => (not_lt_of_ge hY.le) hy.1

    rw [physicalMomentPoint,if_neg hn]
    apply Complex.ext
    · rw [cartPoint_re,hX]
    · exact cartPoint_im _ _

  refine ⟨hSource w₀ (hwIm.symm ▸ hBelow) hwRe,?_⟩

  -- B49 on the literal LOWER source.
  -- No conjugation of c or the weight.

  obtain ⟨Yp,Ym,hW,hE,_⟩ :=
    firstMode_vertical_Y₂_ordinary_banks
      (q:=q) (t:=ε^8) (d:=d) (ε:=ε)
      c false hb hd hρ hχ hEnds hI

  change Tendsto Y₂
    (𝓝[{z : ℂ | z.re<a}] (cartPoint a (-b-ε^8)))
    (𝓝 Yp) at hW

  change Tendsto Y₂
    (𝓝[{z : ℂ | a<z.re}] (cartPoint a (-b-ε^8)))
    (𝓝 Ym) at hE

  rw [←hw₀] at hW hE

  -- Both finite ordinary limits yield local
  -- ambient bounds on their strict sides.

  have hCap {D : Set ℂ} {v : ℂ}
      (hv : Tendsto Y₂ (𝓝[D] w₀) (𝓝 v)) :
      ∀ᶠ w in 𝓝 w₀, w∈D → ‖Y₂ w‖≤‖v‖+1 := by

    have ht : Tendsto (fun z : ℂ => ‖z‖)
        (𝓝 v) (𝓝 ‖v‖) :=
      continuous_norm.continuousAt

    have hn := (ht.comp hv).eventually
      (Iio_mem_nhds
        (show ‖v‖<‖v‖+1 by linarith))

    exact (eventually_nhdsWithin_iff.mp hn).mono
      (fun w hw hD => (hw hD).le)

  let M := max (‖Yp‖+1) (‖Ym‖+1)

  have hM : 0≤M :=
    (by positivity : 0≤‖Yp‖+1).trans
      (le_max_left _ _)

  have hNear : ∀ᶠ w in 𝓝 w₀, w.im< -b :=
    Complex.continuous_im.continuousAt.tendsto.eventually
      (Iio_mem_nhds (hwIm.symm ▸ hBelow))

  refine ⟨M,hM,?_⟩

  filter_upwards [hCap hW,hCap hE,hNear]
    with w hw he hy

  intro hoff

  have hNe : w.re≠a :=
    fun hx => hoff (hSource w hy hx)

  rcases lt_or_gt_of_ne hNe with hL|hR

  · exact (hw hL).trans (le_max_left _ _)
  · exact (he hR).trans (le_max_right _ _)

end
end Nuttall.DeficitII
