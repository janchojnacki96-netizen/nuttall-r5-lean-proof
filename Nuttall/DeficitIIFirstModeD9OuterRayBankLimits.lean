import Nuttall.DeficitIIFirstModeD9CompactRawRayBanks
import Nuttall.DeficitIIFirstModeExteriorAnalytic

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open Airy Airy.Saddle PhysicalVerticalJumpBound LensEndpointAngles LensHorizontalOverlap
open LensPhysicalOrientation SzegoRegularizedTrace SzegoInfinity CurvedQuarterRoot OuterModel JumpAlgebra
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- At every point off the original cut, multiplying the exact raw row
by its own outer inverse transports its ordinary bank limit into the
Hilbert row used by the stopped Cauchy operator. -/
theorem firstMode_lip_raw_row_tendsto_of_lens_row
    {q p : ℕ} {a b u h R lam d ε Xr L η B K : ℝ} {ell : ℂ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d) U V W)
    {z : ℂ} (hCut : z∉curvedCut b χ) {l : Filter ℂ} (hl : l≤𝓝 z)
    {A : Fin 2 → ℂ}
    (hA : Tendsto (firstModeLensRow none q p a b u h R lam d ε χ c ell) l (𝓝 A)) :
    Tendsto (firstModeLipRawRow q p a b u h R lam d ε χ c ell none) l
      (𝓝 (WithLp.toLp 2 (A ᵥ* firstModeOuterModelInv a b d χ z) : D8Row)) := by
  let S := firstModeLensRow none q p a b u h R lam d ε χ c ell
  let Ni := firstModeOuterModelInv a b d χ
  have hh : Tendsto (fun w => S w ᵥ* Ni w) l (𝓝 (A ᵥ* Ni z)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [Matrix.vecMul_apply_eq_sum,Fin.sum_univ_two]
    have hn (i : Fin 2) : Tendsto (fun w => Ni w i j) l (𝓝 (Ni z i j)) :=
      (firstModeOuterModelInv_analyticAt_signed HS hCut i j).continuousAt.tendsto.mono_left hl
    have hs (i : Fin 2) : Tendsto (fun w => S w i) l (𝓝 (A i)) :=
      tendsto_pi_nhds.mp hA i
    exact ((hs 0).mul (hn 0)).add ((hs 1).mul (hn 1))
  have hTo : Continuous (WithLp.toLp 2 : (Fin 2 → ℂ) → D8Row) := PiLp.continuous_toLp _ _
  exact hTo.continuousAt.tendsto.comp hh

end
end Nuttall.DeficitII
