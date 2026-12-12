import Nuttall.DeficitIMellinActualNormalizedRow
import Nuttall.DeficitISzegoLocalInfinity

/-! Outside the compact lens and endpoint disks, the final row in
§9 is U N⁻¹. Here we prove decay of this literal product from the
same local Szegő package. Constructing or matching the other
pieces of the final row is not part of this infinity result. -/
namespace Nuttall.DeficitI

open Complex Set Filter Bornology
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoLocalInfinity
open Nuttall.DeficitI.SzegoRegularizedTrace Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.CurvedQuarterRoot Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.OuterLog
open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

/-- The literal inverse of the §7 outer model, on the same curved
graph and with the same weight log used for the source data. -/
def physicalMellinOuterModelInv (a b d : ℝ) (χ : ℝ → ℝ) (w : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  outerModelInv (szegoInfinity a b χ (deriv χ) (weightLog d)) (curvedGamma a b χ w)
    (szegoFunction a b χ (deriv χ) (weightLog d) w)

/-- Explicit right multiplication by N⁻¹, with no conjugation. -/
def physicalMellinExteriorRow (q p : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell w : ℂ) : ℂ × ℂ :=
  let U := physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w
  let N := physicalMellinOuterModelInv a b d χ w
  (U.1*N 0 0+U.2*N 1 0,U.1*N 0 1+U.2*N 1 1)

private theorem norm_entry_eventually_le_two
    {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : Tendsto F (cocompact ℂ) (𝓝 1)) (i j : Fin 2) :
    ∀ᶠ w : ℂ in cocompact ℂ, ‖F w i j‖≤2 := by
  let c : ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  have hEntry : Tendsto (fun w => F w i j) (cocompact ℂ) (𝓝 c) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF i) j
  have hc : ‖c‖≤1 := by
    fin_cases i <;> fin_cases j <;> simp [c,Matrix.one_apply]
  have hSmall : ∀ᶠ w : ℂ in cocompact ℂ, ‖F w i j-c‖<1 := by
    simpa only [Metric.mem_ball,dist_eq_norm] using
      hEntry.eventually (Metric.ball_mem_nhds c (by norm_num : (0:ℝ)<1))
  filter_upwards [hSmall] with w hw
  calc
    ‖F w i j‖≤‖F w i j-c‖+‖c‖ := by
      simpa only [sub_add_cancel] using (norm_add_le (F w i j-c) c)
    _ ≤ 2 := by linarith only [hw,hc]

/-- The exact exterior product has the same fixed-row decay.
This proof invokes the established matrix normalization N⁻¹→I,
not a new uniform bound near an endpoint or anywhere on the cut. -/
theorem actual_mellin_exteriorRow_decay_of_D7
    {q p : ℕ} (hp : 0<p) {a b u h R lam d ε Xr L η B G : ℝ}
    {χ : ℝ→ℝ} {U V W : Set ℂ} (DP : PhaseData a b u h R lam ε)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ)
    (hFar : ∃ RF KF : ℝ, 0<RF ∧ 0≤KF ∧
      ∀ w : ℂ, RF≤‖w‖ → w∉range (physicalMomentPoint a b χ) →
        ‖physicalMellinY₂ q p a b d ε χ c w‖≤KF/‖w‖^(p+1)) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ w : ℂ in cocompact ℂ,
      w∉range (physicalMomentPoint a b χ) →
      ‖(physicalMellinExteriorRow q p a b u h R lam d ε χ c ell w).1‖≤C/‖w‖ ∧
      ‖(physicalMellinExteriorRow q p a b u h R lam d ε χ c ell w).2‖≤C/‖w‖ := by
  obtain ⟨C,hC,hU⟩ := actual_mellin_normalizedRow_decay_of_D7 hp DP hDegree HS c ell hFar
  let N (w : ℂ) := physicalMellinOuterModelInv a b d χ w
  have hN : Tendsto N (cocompact ℂ) (𝓝 1) :=
    (localOuterModel_and_inverse_tendsto_one HS).2
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hU,norm_entry_eventually_le_two hN 0 0,norm_entry_eventually_le_two hN 0 1,
    norm_entry_eventually_le_two hN 1 0,norm_entry_eventually_le_two hN 1 1] with
    w hwU h00 h01 h10 h11
  intro hwOff
  obtain ⟨h₁,h₂⟩ := hwU hwOff
  let u₁ := (physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w).1
  let u₂ := (physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w).2
  have H (x y : ℂ) (hx : ‖x‖≤2) (hy : ‖y‖≤2) :
      ‖u₁*x+u₂*y‖≤(4*C)/‖w‖ := by
    calc
      _ ≤ ‖u₁‖*‖x‖+‖u₂‖*‖y‖ := by
        simpa only [norm_mul] using (norm_add_le (u₁*x) (u₂*y))
      _ ≤ (C/‖w‖)*2+(C/‖w‖)*2 :=
        add_le_add
          (mul_le_mul h₁ hx (norm_nonneg _) (div_nonneg hC (norm_nonneg _)))
          (mul_le_mul h₂ hy (norm_nonneg _) (div_nonneg hC (norm_nonneg _)))
      _ = (4*C)/‖w‖ := by ring
  exact ⟨H _ _ h00 h10,H _ _ h01 h11⟩

end

#print axioms Nuttall.DeficitI.actual_mellin_exteriorRow_decay_of_D7

end Nuttall.DeficitI
