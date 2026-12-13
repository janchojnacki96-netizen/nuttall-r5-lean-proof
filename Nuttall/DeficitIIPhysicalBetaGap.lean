import Nuttall.DeficitIIPhysicalBetaMargin
import Nuttall.DeficitIIPhysicalActionStability
import Nuttall.DeficitIIPhysicalJointNeighborhood
import Nuttall.DeficitIIFiveRankIndexReceipt
import Nuttall.DeficitIINeighboringAmplitudeIdentity
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

noncomputable section

local notation "B" => (2*Real.log 2)

/-- The literal integer rank of the D60 point. -/
def d61RankParameter
    {t₀ : ℝ}
    {center : ℕ → Fin 5 → ℝ}
    (W : ℕ → ℝ)
    (i : D60WindowPoint t₀ center) : ℝ :=

  (tempoCandidateRank W (tempoA16U W)
    i.q i.j.val : ℝ)/(i.q:ℝ)

/-- The conjugate gap at the common C18 base. -/
private theorem d61_base_gap :
    ‖conj (c18JointW tempoJointBase) -
      c18JointW tempoJointBase‖ = 4 := by

  have hw :
      c18JointW tempoJointBase = 2*I := by

    norm_num [c18JointW,c18Square,
      tempoJointW,tempoJointBase]

  rw [c10_conj_gap,norm_mul,
    Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,hw]

  norm_num [Complex.mul_im]

/-- Supply the exact C10 gap hypothesis on
the uniform D60 physical window filter.

The upper point is the supplied A52 saddle.
The lower point is its actual conjugate.
No new stationary root is selected. -/
theorem d61_physical_beta_gap
    (t₀ : ℝ)
    (center : ℕ → Fin 5 → ℝ)
    (W : ℕ → ℝ)

    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀)

    (z v : D60WindowPoint t₀ center → ℂ)

    (hActual :

      ∀ᶠ i in d60WindowFilter t₀ center,

        ∃ (S : TempoA16Saddle
              i.e (d61RankParameter W i))
          (χ : ℝ → ℝ)
          (ζ : ℂ),

          A52StationaryData S χ ζ B ∧

          z i = c18W S.a S.b ζ ∧

          v i = conj (z i)) :

    Tendsto
      (fun i => ‖v i-z i‖)
      (d60WindowFilter t₀ center)
      (𝓝 (4:ℝ)) := by

  let G (x : TempoJointSpace) : ℝ :=
    ‖conj (c18JointW x)-c18JointW x‖

  -- The actual C18 coordinate map is continuous.
  have hWcont : Continuous c18JointW := by

    have h0 :
        Continuous
          (fun x : TempoJointSpace => x.1 0) :=
      (continuous_apply (0:Fin 7)).comp
        continuous_fst

    have h1 :
        Continuous
          (fun x : TempoJointSpace => x.1 1) :=
      (continuous_apply (1:Fin 7)).comp
        continuous_fst

    change Continuous
      (fun x : TempoJointSpace =>
        x.1 0+x.1 1*I+I*x.2^2)

    exact
      (h0.add (h1.mul continuous_const)).add
        (continuous_const.mul
          (continuous_snd.pow 2))

  have hGcont :
      ContinuousAt G tempoJointBase :=
    ((Complex.continuous_conj.comp hWcont).sub
      hWcont).norm.continuousAt

  have hG0 : G tempoJointBase = 4 :=
    d61_base_gap

  apply Metric.tendsto_nhds.mpr

  intro η hη

  obtain ⟨r,hr,hBall⟩ :=
    Metric.continuousAt_iff.mp hGcont η hη

  -- D25 gives the required joint neighborhood,
  -- uniformly for the original physical windows.
  have hJoint :

      ∀ᶠ i in d60WindowFilter t₀ center,

        ∀ (S : TempoA16Saddle
              i.e (d61RankParameter W i))
          (ζ : ℂ),

          (7/16:ℝ)*‖ζ‖ ≤
            ‖((B*i.e:ℝ):ℂ)‖ →

          (c18Params
            S.a S.b S.u S.h S.R i.e,ζ)
              ∈ ball tempoJointBase r := by

    unfold d60WindowFilter

    apply Filter.eventually_comap.mpr

    filter_upwards [

      eventually_tempo_mesh_le_cubic t₀,

      eventually_a56_five_rank_indices
        t₀ W hW,

      eventually_d25_physical_joint_ball
        t₀ (2*B^2) B r
        (by positivity) c10_B_pos hr]

      with q Hmesh Hrank H25

    intro i hi S ζ hsize

    subst q

    let e₀ := d60Eps0 i

    have hmove :
        |i.e-center i.q i.j| ≤ 10/(i.q:ℝ) :=
      abs_le.mpr
        ⟨by linarith only [i.window.1],
         by linarith only [i.window.2]⟩

    have hclose :
        |i.e-e₀| ≤ (2*B^2+1)*e₀^3 := by

      calc
        _ =
            |(i.e-center i.q i.j)+
              (center i.q i.j-e₀)| := by
          congr 1 <;> ring

        _ ≤ |i.e-center i.q i.j|+
              |center i.q i.j-e₀| :=
          abs_add_le _ _

        _ ≤ e₀^3+2*B^2*e₀^3 :=
          add_le_add
            (hmove.trans (Hmesh i.hq))
            i.close

        _ = _ := by ring

    -- A56: same literal integer rank.
    have hnear :
        |d61RankParameter W i-
          (1+e₀*tempoA16CentralU e₀)|
            ≤ 10/(i.q:ℝ) := by

      exact (Hrank i.hq i.j).2.1.trans
        (div_le_div_of_nonneg_right
          (by norm_num) (by positivity))

    obtain ⟨_,_,_,Hall⟩ :=
      H25 i.hq i.e (d61RankParameter W i)
        hclose hnear

    exact (Hall S ζ hsize).2.1

  -- Use the SAME actual root supplied to C10.
  filter_upwards [hActual,hJoint]
    with i hi hji

  obtain ⟨S,χ,ζ,hData,hz,hv⟩ := hi

  let x : TempoJointSpace :=
    (c18Params S.a S.b S.u S.h S.R i.e,ζ)

  have hx : x ∈ ball tempoJointBase r :=
    hji S ζ hData.size

  have hw : c18JointW x = z i := by

    dsimp only [x]

    rw [hz,c18_joint_w_literal]

  have hGap :
      G x = ‖v i-z i‖ := by

    unfold G

    rw [hw,hv]

  have J :=
    hBall (mem_ball.mp hx)

  rw [hG0,hGap] at J

  exact J

end
end Nuttall.DeficitII
