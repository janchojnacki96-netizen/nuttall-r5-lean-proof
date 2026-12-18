import Nuttall.DeficitIINeighboringAmplitudeIdentity
import Nuttall.DeficitIISaddlePhysicalComposition
import Nuttall.DeficitIIPhysicalJointNeighborhood
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

def d50OpenWindow
    (e₀ q M : ℝ) : Set TempoParam :=
  {p |
    |p.1-e₀| < (M+1)*e₀^3 ∧
    |p.2-(1+e₀*tempoA16CentralU e₀)| < 10/q}

theorem d50_open_window
    (e₀ q M : ℝ) :
    IsOpen (d50OpenWindow e₀ q M) := by

  unfold d50OpenWindow

  exact
    (isOpen_lt
      (continuous_abs.comp
        (continuous_fst.sub continuous_const))
      continuous_const).inter
    (isOpen_lt
      (continuous_abs.comp
        (continuous_snd.sub continuous_const))
      continuous_const)

/-- Actual neighboring receipts on the entire
open physical tuning window.

The existing D35 uniqueness receipt is retained.
No second analytic germ is constructed. -/
theorem d50_physical_neighboring_window
    (t₀ M B : ℝ)
    (hM : 0 ≤ M)
    (hB : 0 < B)
    (X : TempoParam → TempoJointSpace)
    (s : ℝ)
    (hs : 0 < s)
    (α : ℂ)
    (hα : α^2 = I)

    (h35 : ∀ᶠ p in 𝓝 ((0,1):TempoParam),

      0 ≤ p.1 →
      0 < p.2 →
      p.2 ≤ 4/3 →

      ∀ (S : TempoA16Saddle p.1 p.2)
        (z : ℂ),

        z ∈ ball (0:ℂ) s →

        z*tempoSaddleH S.a S.b S.u S.h S.R
          p.1 (z^2) = ((B*p.1:ℝ):ℂ) →

        X p =
          (c18Params
            S.a S.b S.u S.h S.R p.1,z)) :

    ∃ r > 0, r ≤ 1 ∧

      ∀ᶠ q : ℕ in atTop,
        ∀ hq : 0 < q,

        let e₀ := tempoPhysicalEps q hq t₀
        let U := d50OpenWindow e₀ (q:ℝ) M

        ∀ χ : TempoParam → ℝ → ℝ,

        ∃ A P : TempoParam → ℂ,

          ∀ p ∈ U,

          ∀ᶠ v in 𝓝 p,

            (A v =
              c18JointPhi (X v)+c18Period v.2-
                ((B*v.1:ℝ):ℂ)*
                  c18JointW (X v) ∧

             P v = d17P B (X v)) ∧

            (0 < v.1 ∧

              ∃ (S : TempoA16Saddle v.1 v.2)
                (z : ℂ),

                X v =
                  (c18Params
                    S.a S.b S.u S.h S.R v.1,z) ∧

                C18Disk S.a S.b S.u S.h S.R
                  v.2 v.1 r α ∧

                z ∈ ball (0:ℂ) r ∧

                z*tempoSaddleH
                  S.a S.b S.u S.h S.R
                  v.1 (z^2) =
                    ((B*v.1:ℝ):ℂ)) := by

  classical

  obtain ⟨η,hη,Hη⟩ :=
    Metric.eventually_nhds_iff_ball.mp h35

  obtain ⟨r,hr,hr1,s₀,hs₀,hsr,N,hN,E,hE,H33⟩ :=
    d33_physical_saddle_composition
      t₀ M B hM hB α hα

  let G := 3*tempoA16L+tempoA16Band M+3
  let δ := min η (1/4:ℝ)
  let ρ := min s (δ/(G+1))

  have hBand : 0 ≤ tempoA16Band M := by
    unfold tempoA16Band
    positivity

  have hG : 0 < G := by
    dsimp [G,tempoA16L,tempoA16Band]
    positivity

  have hδ : 0 < δ :=
    lt_min hη (by norm_num)

  have hρ : 0 < ρ :=
    lt_min hs (by positivity)

  refine ⟨r,hr,hr1,?_⟩

  filter_upwards [
    H33,
    eventually_d25_physical_joint_ball
      t₀ M B ρ hM hB hρ]
    with q H33' H25

  intro hq e₀ U χ

  have hU : IsOpen U :=
    d50_open_window e₀ (q:ℝ) M

  -- Actual physical data throughout U.
  have hData (v : U) :

      v.val ∈ ball ((0,1):TempoParam) η ∧

      0 < v.val.1 ∧
      0 < v.val.2 ∧
      v.val.2 ≤ 4/3 ∧

      ∃ (S : TempoA16Saddle v.val.1 v.val.2)
        (z : ℂ),

        z ∈ ball (0:ℂ) s ∧

        z*tempoSaddleH S.a S.b S.u S.h S.R
          v.val.1 (z^2) = ((B*v.val.1:ℝ):ℂ) ∧

        C18Disk S.a S.b S.u S.h S.R
          v.val.2 v.val.1 r α ∧

        let w := c18W S.a S.b z

        S.a < w.re ∧
        S.b ≤ w.im ∧

        ‖w-cartPoint S.a S.b‖ < r^2 ∧

        c18ActualLift S.a S.b (χ v.val) w = z := by

    have hv :
        |v.val.1-e₀| < (M+1)*e₀^3 ∧
        |v.val.2-(1+e₀*tempoA16CentralU e₀)|
          < 10/(q:ℝ) :=
      v.property

    obtain ⟨_,_,⟨S⟩,hAll33⟩ :=
      H33' hq v.val.1 v.val.2
        hv.1.le hv.2.le

    obtain ⟨disk,_,hBranch⟩ :=
      hAll33 S

    obtain ⟨z,⟨_,hstat,hsize,hwR,hwI,
        hwMove,hLift,_,_,_⟩,_⟩ :=
      hBranch (χ v.val)

    obtain ⟨he,he1,_,hAll25⟩ :=
      H25 hq v.val.1 v.val.2
        hv.1.le hv.2.le

    obtain ⟨hband,hx,_⟩ :=
      hAll25 S z hsize

    rw [mem_ball,Prod.dist_eq] at hx

    have hzs : z ∈ ball (0:ℂ) s :=
      mem_ball.mpr
        (((le_max_right _ _).trans_lt hx).trans_le
          (min_le_left _ _))

    have hpar :
        dist
          (c18Params S.a S.b S.u S.h S.R v.val.1)
          tempoJointBase.1 < ρ :=
      (le_max_left _ _).trans_lt hx

    have heρ : v.val.1 < ρ := by

      have J :=
        (dist_pi_lt_iff hρ).mp hpar (5:Fin 7)

      change dist (v.val.1:ℂ) (0:ℂ) < ρ at J

      rwa [dist_zero_right,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos he] at J

    -- A18: uniform physical parameter distance.
    have hd :=
      a18_saddle_dist_le
        S he.le he1 hBand hband

    change dist (a18Parameters S) a18P0 ≤
      G*v.val.1 at hd

    have hc :=
      (dist_pi_le_iff
        (mul_nonneg hG.le he.le)).mp hd

    have hpDist :
        dist v.val ((0,1):TempoParam)
          ≤ G*v.val.1 := by

      change
        max (dist v.val.1 0)
          (dist v.val.2 1) ≤ G*v.val.1

      exact max_le
        (by simpa [a18Parameters,a18P0]
          using hc 6)
        (by simpa [a18Parameters,a18P0]
          using hc 5)

    have hGe : G*v.val.1 < δ := by

      have J :=
        (lt_div_iff₀
          (show 0 < G+1 by positivity)).mp
            (heρ.trans_le (min_le_right _ _))

      nlinarith only [J,he.le]

    have hpδ :
        dist v.val ((0,1):TempoParam) < δ :=
      hpDist.trans_lt hGe

    have hpη :
        v.val ∈ ball ((0,1):TempoParam) η :=
      mem_ball.mpr
        (hpδ.trans_le (min_le_left _ _))

    have hlam :
        |v.val.2-1| < 1/4 := by

      have J :=
        (le_max_right (dist v.val.1 0)
          (dist v.val.2 1)).trans_lt hpδ

      rw [Real.dist_eq] at J

      exact J.trans_le (min_le_right _ _)

    have hlam0 : 0 < v.val.2 := by
      linarith only [(abs_lt.mp hlam).1]

    have hlamU : v.val.2 ≤ 4/3 := by
      linarith only [(abs_lt.mp hlam).2]

    exact ⟨hpη,he,hlam0,hlamU,
      S,z,hzs,hstat,disk,
      hwR,hwI.le,hwMove,hLift⟩

  -- Select literal receipts only.
  -- D46 identifies their root with the
  -- already fixed analytic X.
  have hWitness (v : U) :

      ∃ (S : TempoA16Saddle v.val.1 v.val.2)
        (z : ℂ),

        z ∈ ball (0:ℂ) s ∧

        z*tempoSaddleH S.a S.b S.u S.h S.R
          v.val.1 (z^2) = ((B*v.val.1:ℝ):ℂ) ∧

        C18Disk S.a S.b S.u S.h S.R
          v.val.2 v.val.1 r α ∧

        let w := c18W S.a S.b z

        S.a < w.re ∧
        S.b ≤ w.im ∧

        ‖w-cartPoint S.a S.b‖ < r^2 ∧

        c18ActualLift S.a S.b (χ v.val) w = z :=
    (hData v).2.2.2.2

  choose T Z hTZ using hWitness

  let A (v : TempoParam) : ℂ :=
    if hv : v ∈ U then
      d34Action B (T ⟨v,hv⟩) (χ v) (Z ⟨v,hv⟩)
    else 0

  let P (v : TempoParam) : ℂ :=
    if hv : v ∈ U then
      d34Prefactor B (T ⟨v,hv⟩) (Z ⟨v,hv⟩)
    else 0

  refine ⟨A,P,?_⟩

  -- Existing D46: no repeated phase algebra.
  apply d46_neighboring_amplitude_identity
    B X χ A P U hU (s:=s) hr hr1 hα

  · intro v hv

    exact Hη v (hData ⟨v,hv⟩).1

  · intro v hv

    let w : U := ⟨v,hv⟩

    obtain ⟨_,he,hl,hlU,_⟩ :=
      hData w

    obtain ⟨hz,hstat,disk,hwR,hwI,
      hwMove,hLift⟩ :=
      hTZ w

    exact ⟨he,hl,hlU,T w,Z w,
      hz,hstat,disk,hwR,hwI,hwMove,hLift,
      by simp only [A,dif_pos hv,w],
      by simp only [P,dif_pos hv,w]⟩

end
end Nuttall.DeficitII
