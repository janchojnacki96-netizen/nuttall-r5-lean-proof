import Nuttall.DeficitIISaddlePhysicalRadialEstimates
import Nuttall.DeficitIISaddlePhysicalCenterError
import Nuttall.DeficitIISaddleCurvature
import Nuttall.DeficitIICentralEventualGuards
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Common physical multiplier inputs
    for C41a and A57.

    r is the already selected D33 disk.
    K is the C41 band constant.

    The joint Lipschitz constant is
    independent of D33's derivative bound.

    No physical saddle or root is chosen. -/
theorem eventually_a60_physical_multiplier_guards
    (t₀ M B A K r : ℝ)

    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hB : 0 < B)
    (hA : 0 ≤ A)
    (hK : 0 < K)
    (hr : 0 < r) :

    ∃ ρ > 0, ∃ C > 0, ∃ N > 0,

      (∀ x ∈ ball tempoJointBase ρ,
        ∀ y ∈ ball tempoJointBase ρ,

          ‖tempoJointH x-tempoJointH y‖ ≤
            N*dist x y) ∧

      ∀ᶠ q : ℕ in atTop,

        ∀ (hq : 0 < q) (ec e lam : ℝ),

          let e₀ :=
            tempoPhysicalEps q hq t₀

          |ec-e₀| ≤ M*e₀^3 →

          e ∈ Icc
            (ec-10/(q:ℝ))
            (ec+10/(q:ℝ)) →

          |lam-(1+e₀*tempoA16CentralU e₀)|
            ≤ 10/(q:ℝ) →

          ∀ (S : TempoA16Saddle e lam)
            (z : ℂ),

            |S.a| ≤ A*e^3 →

            (7/16:ℝ)*‖z‖ ≤
              ‖((B*e:ℝ):ℂ)‖ →

            let H :=
              tempoSaddleH
                S.a S.b S.u S.h S.R e

            0 < e ∧ e ≤ 1 ∧

            -- C41: preserve the D33 radius.
            K*e < r ∧

            d25JointSize K A*e <
              min ρ 1 ∧

            d30GeomSize A*e ≤ 1/6 ∧

            -- Actual multiplier at the tip.
            ‖H 0-1‖ ≤ C*e ∧

            C*e+3*N*K^2*e^2 ≤ 1 ∧

            (d30ImagBudget A+3*N*K^2)*e
              ≤ 1/2 ∧

            -- A57: the SAME supplied root.
            ‖H (z^2)-1‖ ≤ 1/16 := by

  obtain ⟨ρ,hρ,NL,hNL,hLip⟩ :=
    d31_joint_multiplier_lipschitz

  obtain ⟨C,hC,NR,hNR,M0,hM0,HRad⟩ :=
    d31_physical_radial_estimates
      t₀ M B hM hB

  let N := max NL NR

  have hN : 0 < N :=
    hNL.trans_le (le_max_left _ _)

  let K₀ := 16*B/7

  have hK₀ : 0 < K₀ := by
    unfold K₀
    positivity

  let T := d25JointSize K A

  have hT : 0 < T := by
    unfold T d25JointSize
    exact
      (show 0 < 16*K/7 by positivity).trans_le
        (le_max_right _ _)

  have hGeom : 0 ≤ d30GeomSize A := by
    unfold d30GeomSize tempoA16L
    positivity

  have hImag : 0 ≤ d30ImagBudget A := by
    unfold d30ImagBudget
    positivity

  -- One scalar budget for all remaining
  -- C41 and A57 smallness requirements.

  let Q :=
    1+C+3*N*K^2+
      d30ImagBudget A+
      d30GeomSize A+N*K₀^2

  have hQ : 0 < Q := by
    unfold Q
    positivity

  let εmax :=
    min (r/K)
      (min ((min ρ 1)/T)
        (1/(16*Q)))

  have hεmax : 0 < εmax :=
    lt_min (div_pos hr hK)
      (lt_min
        (div_pos (lt_min hρ zero_lt_one) hT)
        (by positivity))

  refine ⟨ρ,hρ,C,hC,N,hN,?_,?_⟩

  · intro x hx y hy

    exact (hLip x hx y hy).trans
      (mul_le_mul_of_nonneg_right
        (le_max_left _ _)
        dist_nonneg)

  · filter_upwards [

      HRad,

      eventually_tempo_mesh_le_cubic t₀,

      eventually_c27_window_small
        t₀ M εmax ht₀ hM hεmax

      ] with q H31 HMesh HSmall

    intro hq ec e lam e₀
      hcenter hwin hnear S z ha hz H

    have hdev : |e-ec| ≤ 10/(q:ℝ) :=
      abs_le.mpr
        ⟨by linarith only [hwin.1],
         by linarith only [hwin.2]⟩

    have hclose :
        |e-e₀| ≤ (M+1)*e₀^3 := by

      calc
        _ = |(e-ec)+(ec-e₀)| := by
          congr 1 <;> ring

        _ ≤ _ := abs_add_le _ _

        _ ≤ e₀^3+M*e₀^3 :=
          add_le_add
            (hdev.trans (HMesh hq))
            hcenter

        _ = _ := by ring

    -- D31 at the supplied physical saddle.
    -- Ignore its Nonempty saddle receipt.

    obtain ⟨he,he1,_,hAll⟩ :=
      H31 hq e lam hclose hnear

    obtain ⟨hCenter,hRad,_,_,_⟩ :=
      hAll S z hz

    have heSmall : e < εmax :=
      (HSmall hq ec e hcenter hwin).2

    have hDiskSmall : K*e < r := by

      have J :=
        (lt_div_iff₀ hK).mp
          (heSmall.trans_le
            (min_le_left _ _))

      simpa only [mul_comm] using J

    have hSize :
        d25JointSize K A*e <
          min ρ 1 := by

      have J :=
        (lt_div_iff₀ hT).mp
          (heSmall.trans_le
            ((min_le_right _ _).trans
              (min_le_left _ _)))

      change T*e < min ρ 1

      simpa only [mul_comm] using J

    have hQe : Q*e < 1/16 := by

      have J :=
        (lt_div_iff₀
          (show 0 < 16*Q by positivity)).mp
          (heSmall.trans_le
            ((min_le_right _ _).trans
              (min_le_right _ _)))

      nlinarith only [J]

    have hCoef (x : ℝ) (hx : x ≤ Q) :
        x*e ≤ 1/16 :=
      (mul_le_mul_of_nonneg_right
        hx he.le).trans hQe.le

    have hNK : 0 ≤ 3*N*K^2 := by
      positivity

    have hNK₀ : 0 ≤ N*K₀^2 := by
      positivity

    have hD30 :
        d30GeomSize A*e ≤ 1/6 := by

      have J :=
        hCoef (d30GeomSize A) (by
          unfold Q
          linarith only [
            hC.le,hNK,hImag,hNK₀])

      exact J.trans (by norm_num)

    have he2 : e^2 ≤ e := by
      nlinarith only [
        mul_nonneg he.le
          (sub_nonneg.mpr he1)]

    have hSmallRe :
        C*e+3*N*K^2*e^2 ≤ 1 := by

      have J :=
        hCoef (C+3*N*K^2) (by
          unfold Q
          linarith only [
            hImag,hGeom,hNK₀])

      have J' :=
        mul_le_mul_of_nonneg_left
          he2 hNK

      nlinarith only [J,J']

    have hSmallIm :
        (d30ImagBudget A+3*N*K^2)*e
          ≤ 1/2 := by

      have J :=
        hCoef
          (d30ImagBudget A+3*N*K^2)
          (by
            unfold Q
            linarith only [
              hC.le,hGeom,hNK₀])

      exact J.trans (by norm_num)

    -- D30: actual imaginary center error.

    have hImCenter :
        |(H 0).im-e| ≤
          d30ImagBudget A*e^2 :=
      d30_physical_center_im_error
        S he.le he1 hA ha hD30

    -- D33's supplied root-size receipt.

    have hzK : ‖z‖ ≤ K₀*e := by

      have J := hz

      rw [Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (mul_pos hB he)] at J

      unfold K₀

      linarith only [J]

    -- Increase the radial constant to the
    -- common Lipschitz constant N.

    have hLocal :
        ‖H (z^2)-H 0‖ ≤ N*‖z‖^2 := by

      have J :
          ‖H (z^2)-H 0‖ ≤ NR*‖z‖^2 := by
        simpa only [norm_pow] using hRad

      exact J.trans
        (mul_le_mul_of_nonneg_right
          (le_max_right _ _)
          (sq_nonneg ‖z‖))

    have hVbound :=
      (tempoSaddle_multiplier_at_saddle
        he.le he1 hK₀.le hN.le
        hzK hLocal hCenter hImCenter).1

    have hV :
        ‖H (z^2)-1‖ ≤ 1/16 :=

      hVbound.trans
        (hCoef (C+N*K₀^2) (by
          unfold Q
          linarith only [
            hNK,hImag,hGeom]))

    exact ⟨he,he1,hDiskSmall,hSize,
      hD30,hCenter,hSmallRe,hSmallIm,hV⟩

end
end Nuttall.DeficitII
