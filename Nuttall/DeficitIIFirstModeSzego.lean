import Nuttall.DeficitIIFirstModeSector
import Nuttall.DeficitISzegoPhysicalTube
import Nuttall.DeficitISzegoActualKBankTraces
import Nuttall.DeficitISzegoLocalInfinity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.SzegoLocalInfinity
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Fixed annular bound for the logarithm
    of the first-mode prefactor. -/
def firstModeSzegoCap (δ Kmax : ℝ) : ℝ :=
  (7/4) *
    (max |Real.log (δ/2)|
      |Real.log (Kmax+δ/4)| + Real.pi) +
  2 * (max |Real.log (1/2)|
    |Real.log (3/2)| + Real.pi)

theorem firstModeSzegoCap_nonneg
    (δ Kmax : ℝ) :
    0 ≤ firstModeSzegoCap δ Kmax := by
  unfold firstModeSzegoCap
  have H₁ :
      0 ≤ max |Real.log (δ/2)|
        |Real.log (Kmax+δ/4)| :=
    (abs_nonneg _).trans (le_max_left _ _)
  have H₂ :
      0 ≤ max |Real.log (1/2)|
        |Real.log (3/2)| :=
    (abs_nonneg _).trans (le_max_left _ _)
  positivity

private theorem close_to_one_log_cap
    {z : ℂ} (hz : ‖z-1‖ ≤ 1/2) :
    ‖Complex.log z‖ ≤
      max |Real.log (1/2)|
        |Real.log (3/2)| + Real.pi := by

  have hlo : (1/2:ℝ) ≤ ‖z‖ := by
    have H := norm_sub_le (1:ℂ) z
    have H' := norm_add_le ((1:ℂ)-z) z
    rw [sub_add_cancel,norm_one,
      norm_sub_rev (1:ℂ) z] at H'
    linarith only [hz,H']

  have hhi : ‖z‖ ≤ (3/2:ℝ) := by
    have H := norm_add_le (z-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at H
    linarith only [hz,H]

  exact principalLog_norm_le_on_annulus
    (by norm_num) hlo hhi

/-- Both rational and Gamma factors have
    bounded principal logarithms in the
    signed Stirling sector. -/
theorem firstModeLog_norm_le_annulus
    {d δ Kmax : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hδ : 0 < δ)
    (hsector : -‖w‖/2 ≤ w.re)
    (hlarge : 144 ≤ d*‖w‖)
    (hlo : δ/2 ≤ ‖w‖)
    (hhi : ‖w‖ ≤ Kmax+δ/4) :
    ‖firstModeLog d w‖ ≤
      firstModeSzegoCap δ Kmax := by

  obtain ⟨_,hRat,hGamma⟩ :=
    firstMode_sector_factor_data
      hd hsector hlarge

  have hLog :=
    principalLog_norm_le_on_annulus
      (half_pos hδ) hlo hhi

  have hRatLog :=
    close_to_one_log_cap hRat

  have hGammaLog :=
    close_to_one_log_cap hGamma

  have hMain :
      ‖(7/4:ℂ)*Complex.log w‖ ≤
        (7/4:ℝ) *
          (max |Real.log (δ/2)|
            |Real.log (Kmax+δ/4)|+Real.pi) := by
    rw [norm_mul,
      show ‖(7/4:ℂ)‖ = (7/4:ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left
      hLog (by norm_num)

  unfold firstModeLog firstModeSzegoCap

  calc
    _ ≤
        ‖(7/4:ℂ)*Complex.log w‖ +
        ‖Complex.log (ratFactor d w)‖ +
        ‖Complex.log (gammaFactor d w)‖ :=
      (norm_add_le _ _).trans
        (add_le_add_right (norm_add_le _ _) _)

    _ ≤ _ := by
      linarith only [hMain,hRatLog,hGammaLog]

/-- All analytic Szego inputs are derived
    from the actual signed cut geometry.

    The guard is univ: only local source balls,
    not a positive Mellin half-plane, are used. -/
theorem firstModeSzegoLocalTubeData_signed
    {a b Xr L δ Kmax d r : ℝ}
    {χ : ℝ → ℝ}
    (D : SzegoData a b Xr L 1
      χ (deriv χ) (fun z : ℂ => z) univ)
    (H : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (hδ : 0 < δ)
    (hd : 0 < d)
    (ha : |a| ≤ δ/8)
    (hr : 0 < r)
    (hrδ : r ≤ δ/8)
    (hlarge : 144 ≤ d*(δ/2)) :
    SzegoLocalTubeData
      a b Xr L (δ/8)
      (firstModeSzegoCap δ Kmax/(δ/8))
      (firstModeSzegoCap δ Kmax)
      χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) univ := by

  let K := curvedCut b χ
  let U := physicalCutTube K r
  let V := firstModeLogDomain d
  let η := δ/8
  let G := firstModeSzegoCap δ Kmax

  have hη : 0 < η := by unfold η; positivity
  have hG : 0 ≤ G :=
    firstModeSzegoCap_nonneg _ _

  have hAnal :=
    firstModeLog_analyticOnNhd hd

  have hWide (w : ℂ)
      (hw : w ∈ physicalCutTube K (δ/4)) :
      w ∈ V ∧ ‖firstModeLog d w‖ ≤ G := by

    obtain ⟨hre,hlo,hhi⟩ :=
      H.tube_pointwise hw

    have hsector : -‖w‖/2 ≤ w.re := by
      linarith only
        [(abs_le.mp ha).1,hre,hlo]

    have hlo' : δ/2 ≤ ‖w‖ := by
      linarith only [hlo,hδ]

    have hscaled : 144 ≤ d*‖w‖ :=
      hlarge.trans
        (mul_le_mul_of_nonneg_left hlo' hd.le)

    exact
      ⟨firstModeLogDomain_of_sector
        hd hsector hscaled,
       firstModeLog_norm_le_annulus
        hd hδ hsector hscaled hlo' hhi⟩

  have hUwide :
      U ⊆ physicalCutTube K (δ/4) := by
    intro w hw
    change infDist w K < r at hw
    change infDist w K < δ/4
    linarith only [hw,hrδ,hδ]

  have hDisk
      (s : ℂ) (hs : s ∈ K)
      (z : ℂ) (hz : z ∈ ball s η) :
      closedBall z η ⊆
        physicalCutTube K (δ/4) := by

    intro w hw

    have hdist : dist w s < δ/4 := by
      have H₁ := dist_triangle w z s
      have H₂ := mem_closedBall.mp hw
      have H₃ := mem_ball.mp hz
      dsimp [η] at H₂ H₃
      linarith only [H₁,H₂,H₃]

    change infDist w K < δ/4

    exact
      (infDist_le_dist_of_mem hs).trans_lt
        hdist

  refine
    ⟨D,
     isOpen_physicalCutTube K r,
     fun w hw => (hWide w (hUwide hw)).1,
     convex_univ,
     subset_univ U,
     subset_physicalCutTube hr,
     hAnal,hη,hG,?_,?_,?_⟩

  · intro w hw
    exact (hWide w (hUwide hw)).2

  · intro s hs z hz
    exact
      (hWide z
        (hDisk s hs z hz.1
          (mem_closedBall_self hη.le))).1

  · intro s hs z hz

    have hsub :
        closedBall z η ⊆ V :=
      fun w hw =>
        (hWide w
          (hDisk s hs z hz.1 hw)).1

    have hA :
        AnalyticOnNhd ℂ (firstModeLog d)
          (closedBall z η) :=
      hAnal.mono hsub

    have H₀ :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
        1 hη
        (hA.differentiableOn.diffContOnCl_ball
          subset_rfl)
        (fun w hw =>
          (hWide w
            (hDisk s hs z hz.1
              (sphere_subset_closedBall hw))).2)

    simpa [iteratedDeriv_one] using H₀

end
end Nuttall.DeficitII
