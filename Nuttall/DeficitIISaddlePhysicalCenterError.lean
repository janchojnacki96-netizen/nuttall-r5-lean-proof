import Nuttall.DeficitIIPhysicalJointNeighborhood
import Nuttall.DeficitIISaddleCenterStability
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Metric Filter
open scoped Topology

noncomputable section

def d30GeomSize (L : ℝ) : ℝ :=
  3*tempoA16L+L+3

def d30ImagBudget (L : ℝ) : ℝ :=
  6*L+19*d30GeomSize L

/-- Recover the quadratic imaginary error
from the actual A16 scalar geometry. -/
theorem d30_physical_center_im_error
    {e lam L : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hL : 0 ≤ L)
    (ha : |S.a| ≤ L*e^3)
    (hsmall : d30GeomSize L*e ≤ 1/6) :
    |(tempoSaddleH S.a S.b S.u S.h S.R e 0).im-e|
      ≤ d30ImagBudget L*e^2 := by

  let C := d30GeomSize L

  have hC : 0 ≤ C := by
    dsimp [C,d30GeomSize,tempoA16L]
    positivity

  have hdist :=
    a18_saddle_dist_le S he he1 hL ha

  change dist (a18Parameters S) a18P0 ≤
    C*e at hdist

  have hcoord :=
    (dist_pi_le_iff
      (mul_nonneg hC he)).mp hdist

  have hu : |S.u-1| ≤ C*e := by
    simpa [a18Parameters,a18P0,Real.dist_eq]
      using hcoord 2

  have hh : |S.h-1| ≤ C*e := by
    simpa [a18Parameters,a18P0,Real.dist_eq]
      using hcoord 3

  have hb : |S.b-2| ≤ C*e := by
    simpa [a18Parameters,a18P0,Real.dist_eq]
      using hcoord 1

  have hR : 1 ≤ S.R := by
    linarith only [S.R_box.1]

  exact tempoSaddleH_im_quadratic_error
    he he1 hC hL hsmall hR
    S.a_eq ha hu hh hb

/-- One quadratic error constant for the entire
real D25 tuning box.

No stationarity, amplitude zero or multiplier
estimate is assumed. -/
theorem eventually_d30_physical_center_im_error
    (t₀ M B : ℝ)
    (hM : 0 ≤ M)
    (hB : 0 < B) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (e lam : ℝ),

      let e₀ := tempoPhysicalEps q hq t₀

      |e-e₀| ≤ (M+1)*e₀^3 →

      |lam-(1+e₀*tempoA16CentralU e₀)| ≤
        10/(q:ℝ) →

      0 < e ∧ e ≤ 1 ∧
      Nonempty (TempoA16Saddle e lam) ∧

      ∀ S : TempoA16Saddle e lam,

        |(tempoSaddleH
          S.a S.b S.u S.h S.R e 0).im-e|
          ≤ d30ImagBudget (tempoA16Band M)*e^2 := by

  let L := tempoA16Band M
  let C := d30GeomSize L

  have hL : 0 ≤ L := by
    dsimp [L,tempoA16Band,tempoA16L]
    positivity

  have hC : 0 < C := by
    dsimp [C,d30GeomSize,tempoA16L]
    positivity

  filter_upwards [
    eventually_d25_physical_joint_ball
      t₀ M B 1 hM hB zero_lt_one,

    eventually_tempo_physicalEps_small t₀
      (show (0:ℝ)<1 by norm_num),

    eventually_tempo_physicalEps_small t₀
      (show 0<1/(M+1) by positivity),

    eventually_tempo_physicalEps_small t₀
      (show 0<1/(12*C) by positivity)]
    with q H25 H1 HM HC

  intro hq e lam e₀ hclose hlam

  obtain ⟨he,he1,hS,hAll⟩ :=
    H25 hq e lam hclose hlam

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have he₀1 : e₀ ≤ 1 := (H1 hq).le

  have hm :
      (M+1)*e₀ ≤ 1 := by

    have H := (lt_div_iff₀
      (show 0<M+1 by positivity)).mp
        (HM hq)

    nlinarith only [H]

  have heSq : e₀^2 ≤ e₀ := by
    nlinarith only [
      mul_nonneg he₀.le
        (sub_nonneg.mpr he₀1)]

  have hm2 : (M+1)*e₀^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left heSq
      (by positivity)).trans hm

  have hgap : (M+1)*e₀^3 ≤ e₀ := by

    have H :=
      mul_le_mul_of_nonneg_right hm2 he₀.le

    nlinarith only [H]

  have heHi : e ≤ 2*e₀ := by
    linarith only [(abs_le.mp hclose).2,hgap]

  have hsmall : C*e ≤ 1/6 := by

    have H := (lt_div_iff₀
      (show 0<12*C by positivity)).mp
        (HC hq)

    have J :=
      mul_le_mul_of_nonneg_left heHi hC.le

    nlinarith only [H,J]

  refine ⟨he,he1,hS,?_⟩

  intro S

  -- Extract the physical cubic band from D25.
  -- The zero coordinate only retrieves geometry;
  -- it is not selected as the physical saddle.

  obtain ⟨hband,_,_⟩ :=
    hAll S (0:ℂ) (by simp <;> positivity)

  exact d30_physical_center_im_error
    S he.le he1 hL hband hsmall

end
end Nuttall.DeficitII
