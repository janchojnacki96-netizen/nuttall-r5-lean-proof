import Nuttall.DeficitIIPhysicalJointNeighborhood
import Nuttall.DeficitIISaddleGeometryDerivative
import Nuttall.DeficitIICentralAmplitudeZero
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Metric Filter
open scoped Topology

noncomputable section

/-- One physical analytic geometry on every
closed D18 interval, at fixed real lambda.

No amplitude-zero hypothesis. -/
theorem d28_physical_geometry_slope
    (t₀ B : ℝ)
    (hB : 0 < B) :
    ∃ a : ℝ × ℝ → ℝ,
      AnalyticAt ℝ a (0,1) ∧
      a (0,1) = 0 ∧
      fderiv ℝ a (0,1) (1,0) = 2 ∧

      ∀ᶠ q : ℕ in atTop,
        ∀ (hq : 0 < q) (lam : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |lam-(1+e₀*tempoA16CentralU e₀)| ≤
          10/(q:ℝ) →

        let l := d18Left B e₀

        0 < l ∧ l < e₀ ∧

        ContinuousOn (fun e => a (e,lam))
          (Icc l e₀) ∧

        ∀ e ∈ Icc l e₀,
          Nonempty (TempoA16Saddle e lam) ∧
          HasDerivAt (fun v => a (v,lam))
            (fderiv ℝ a (e,lam) (1,0)) e ∧
          (3/2 : ℝ) ≤
            fderiv ℝ a (e,lam) (1,0) ∧

          ∀ S : TempoA16Saddle e lam,
            S.a = a (e,lam) := by

  obtain ⟨a,ha,ha0,hd0,r,hr,hder⟩ :=
    d19_physical_a_derivative

  let ρ := min r (1/4 : ℝ)

  have hρ : 0 < ρ :=
    lt_min hr (by norm_num)

  have hρr : ρ ≤ r := min_le_left _ _
  have hρcap : ρ ≤ 1/4 := min_le_right _ _

  refine ⟨a,ha,ha0,hd0,?_⟩

  filter_upwards [
    eventually_tempo_physicalEps_small t₀
      (show 0 < ρ/3 by positivity),
    eventually_tempo_physicalEps_small t₀
      (show 0 < 1/(4*tempoA16L) by positivity),
    eventually_tempo_physicalEps_small t₀
      (show 0 < 1/(4*B^2) by positivity),
    eventually_tempo_mesh_le_cubic t₀,
    eventually_d25_physical_joint_ball
      t₀ (2*B^2) B r (by positivity) hB hr]
    with q Hrad HL HB Hmesh Hphys

  intro hq lam e₀ hnear l

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have heRad : e₀ < ρ/3 := Hrad hq

  have he1 : e₀ ≤ 1 := by
    linarith only [heRad,hρcap]

  have he2 : e₀^2 ≤ e₀ := by
    nlinarith only [
      mul_nonneg he₀.le (sub_nonneg.mpr he1)]

  have he3 : e₀^3 ≤ e₀ := by
    have H := mul_le_mul_of_nonneg_right
      he2 he₀.le
    nlinarith only [H,he2]

  have hsmall : 2*B^2*e₀^2 ≤ 1/2 := by

    have H := (lt_div_iff₀
      (show 0 < 4*B^2 by positivity)).mp
        (HB hq)

    have J := mul_le_mul_of_nonneg_left
      he2 (show 0 ≤ 2*B^2 by positivity)

    nlinarith only [H,J]

  obtain ⟨hhalf,hlt⟩ :=
    d18_left_bounds hB he₀ hsmall

  change e₀/2 ≤ l at hhalf
  change l < e₀ at hlt

  have hlpos : 0 < l := by
    linarith only [he₀,hhalf]

  have heL : e₀*tempoA16L ≤ 1/4 := by

    have H := (lt_div_iff₀
      (show 0 < 4*tempoA16L by positivity)).mp
        (HL hq)

    nlinarith only [H]

  let v := tempoA16CentralU e₀

  have hv : v ∈ Icc (1/2) (3/2) :=
    (tempoA16_central_spec he₀.le heL).1

  have hvpos : 0 ≤ v := by
    linarith only [hv.1]

  have hnear' :
      |lam-(1+e₀*v)| ≤ e₀^3 :=
    hnear.trans (Hmesh hq)

  -- Uniform control of the fixed real lambda.

  have hlamDist : |lam-1| ≤ 3*e₀ := by

    calc
      _ = |(lam-(1+e₀*v))+e₀*v| := by
        congr 1 <;> ring

      _ ≤ |lam-(1+e₀*v)|+|e₀*v| :=
        abs_add_le _ _

      _ ≤ e₀^3+e₀*(3/2) := by
        rw [abs_of_nonneg
          (mul_nonneg he₀.le hvpos)]
        exact add_le_add hnear'
          (mul_le_mul_of_nonneg_left hv.2 he₀.le)

      _ ≤ _ := by
        linarith only [he3,he₀.le]

  have hlamSmall : |lam-1| < ρ := by
    linarith only [hlamDist,heRad]

  have hlamPos : 0 < lam := by
    linarith only [
      (abs_lt.mp hlamSmall).1,hρcap]

  have hlamUp : lam ≤ 4/3 := by
    linarith only [
      (abs_lt.mp hlamSmall).2,hρcap]

  -- All points of the closed interval satisfy
  -- D19b and have a literal A16 saddle.

  have hAll (e : ℝ) (he : e ∈ Icc l e₀) :
      Nonempty (TempoA16Saddle e lam) ∧
      HasDerivAt (fun v => a (v,lam))
        (fderiv ℝ a (e,lam) (1,0)) e ∧
      (3/2 : ℝ) ≤
        fderiv ℝ a (e,lam) (1,0) ∧
      ∀ S : TempoA16Saddle e lam,
        S.a = a (e,lam) := by

    have hepos : 0 < e :=
      hlpos.trans_le he.1

    have heSmall : e < ρ := by
      linarith only [he.2,heRad,hρ]

    have hp :
        (e,lam) ∈ ball ((0,1) : ℝ × ℝ) r := by

      simp only [mem_ball,Prod.dist_eq,
        Real.dist_eq,sub_zero,
        abs_of_nonneg hepos.le]

      exact max_lt
        (heSmall.trans_le hρr)
        (hlamSmall.trans_le hρr)

    have hclose :
        |e-e₀| ≤ (2*B^2+1)*e₀^3 := by

      rw [abs_of_nonpos (sub_nonpos.mpr he.2)]

      have H := he.1
      change d18Left B e₀ ≤ e at H
      unfold d18Left at H

      nlinarith only [H,pow_nonneg he₀.le 3]

    obtain ⟨_,_,hS,_⟩ :=
      Hphys hq e lam hclose hnear

    obtain ⟨hd,hlo,hident⟩ :=
      hder (e,lam) hp

    exact ⟨hS,hd,hlo,
      hident hepos.le hlamPos hlamUp⟩

  refine ⟨hlpos,hlt,?_,hAll⟩

  intro e he

  exact (hAll e he).2.1.continuousAt.continuousWithinAt

end
end Nuttall.DeficitII
