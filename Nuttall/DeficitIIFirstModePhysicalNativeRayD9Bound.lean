import Nuttall.DeficitIIFirstModePhysicalNativeJumpFamily
import Nuttall.DeficitIIFirstModeVerticalJump
import Nuttall.DeficitIIFirstModeLensForcing
import Nuttall.DeficitID9QuantitativeGate

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4500000 in
/-- The actual ray contributes the vertical branch of D9, with the
weaker epsilon-cubed coefficient used by the shared window budget.
The exact arclength origin is the corresponding endpoint circle. -/
theorem firstMode_physical_native_ray_d9_bound
    (G : D10ActualStoppedContour)
    {q : ℕ} {a b u h R lam d ε Xr L r B K : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L r B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r) (firstModeLogDomain d) W)
    (hL : 0 ≤ L) (hu : 1/2 ≤ u) (hu' : u ≤ 2) (hh : 0 ≤ h) (hh' : h ≤ 2)
    (hR : 1 ≤ R) (hb : 1 ≤ b) (hb3 : b ≤ 3) (he : 0 < ε) (hemax : ε ≤ 1/100)
    (ha : a = u-h) (hab : |a| ≤ 20*ε^3) (hb₂ : b^2 = 4*u*h) (hs : R = u+h)
    (hl : lam = h*(2/R+ε)) (hd : 144 ≤ d) (hRate : 1920 ≤ (q:ℝ)*ε)
    (circle : Bool → ℝ) (i : D8StoppedArcIndex G.E G.N G.R)
    (tip : Bool) (hi : i.1 = Sum.inl (tip,Sum.inr none)) (aL Ap Am BL : ℝ) :
    let A := d10StoppedSource G.E G.N G.R i
    let Δ := firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle
    ∀ᵐ s ∂(volume : Measure ℝ).restrict A.support,
      d9FourJumpBounds (q:ℝ) (ε^8) aL (ε^3/960) Ap Am BL
        (firstModeVerticalJumpConstant r B K L) ‖Δ i s‖ := by
  intro A Δ
  have hA : A = (G.E tip).analyticSource (.inr none) := by
    rcases i with ⟨parent,child⟩
    change parent = Sum.inl (tip,Sum.inr none) at hi
    subst parent
    rfl
  have hS : A.support = Ioi (0:ℝ) := by
    rw [hA]
    exact (G.E tip).analyticSource_support (.inr none)
  have he₁ : ε ≤ 1 := hemax.trans (by norm_num)
  have hρ₁ : ε^8 ≤ 1 := pow_le_one₀ he.le he₁
  have hσ : sideSign tip=1 ∨ sideSign tip= -1 := by cases tip <;> simp [sideSign]
  have hV : 0 ≤ firstModeVerticalJumpConstant r B K L :=
    firstModeVerticalJumpConstant_nonneg r B K L
  filter_upwards [ae_restrict_mem A.support_measurable] with s hS₀
  have hs₀ : 0 < s := by rwa [hS] at hS₀
  have hh₀ : ε^8 ≤ ε^8+s := le_add_of_nonneg_right hs₀.le
  have hRay := firstModeVerticalDelta_envelope_signed HS hL hu hu' hh hh' hR hb hb3
    he.le hemax ha hab hb₂ hs hl (Nat.cast_nonneg q) hd (pow_pos he 8) hρ₁ hRate hσ hh₀
  have hM : ε^3 ≤ ε := by
    calc
      ε^3 = ε*ε^2 := by ring
      _ ≤ ε := mul_le_of_le_one_right he.le (pow_le_one₀ he.le he₁)
  have hE : Real.exp (-((q:ℝ)*(ε/960)*(ε^8)^(3/2:ℝ))) ≤
      Real.exp (-((q:ℝ)*(ε^3/960)*(ε^8)^(3/2:ℝ))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM (by norm_num)) (Nat.cast_nonneg q)
  have hLast : Real.exp (-(ε^8+s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((pow_nonneg he.le 8).trans hh₀))
  refine Or.inr (Or.inr (Or.inr ?_))
  rw [show Δ i s = firstModeVerticalDelta (q:ℝ) a b u h R lam d ε
    (sideSign tip) χ (ε^8+s) from firstMode_physical_native_jump_family_ray
      G q a b u h R lam d ε χ circle tip i hi s]
  exact hRay.trans ((mul_le_of_le_one_right (mul_nonneg (div_nonneg hV (Real.sqrt_nonneg _)) (Real.exp_pos _).le) hLast).trans
    (mul_le_mul_of_nonneg_left hE (div_nonneg hV (Real.sqrt_nonneg _))))

end
end Nuttall.DeficitII
