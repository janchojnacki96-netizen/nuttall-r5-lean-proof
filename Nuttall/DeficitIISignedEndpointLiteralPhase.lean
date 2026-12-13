import Nuttall.DeficitIISaddleLiteralPhaseMatch
import Nuttall.DeficitIICentralParameterLimit
import Nuttall.DeficitIPhysicalTipCurvedRootLift
import Nuttall.DeficitIMellinActualExteriorWeightPhase
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

set_option autoImplicit false

/-- Literal signed endpoint phase on the
    exterior bank, using the actual curved root.

    The physical radius is tau^2.
    The lower orientation and logarithmic
    period are not borrowed from the upper end. -/
theorem a36_literal_endpoint_ray
    {e lam τ t : ℝ}
    (S : TempoA16Saddle e lam)
    (top : Bool)
    (χ : ℝ → ℝ)
    (hτ : 0 < τ)
    (ht : 0 < t)
    (htτ : t < τ^2) :

    let σ : ℝ := if top then 1 else -1
    let A := endpointPoint S.a S.b σ
    let c := 2*(A-(S.a:ℂ))
    let B₀ := endpointFactor S.b σ

    let H := endpointH c B₀
      (fun ξ => phaseM S.u S.h S.R e (A+ξ))

    let κ := (σ:ℂ)*(Real.pi:ℂ)*I

    let Φ := physicalLocalPhase
      S.a S.u S.h S.R lam e A c B₀

    let w := exteriorPhaseRayPoint S.a S.b σ t
    let T := curvedRoot S.a S.b χ w
    let v := T/rootFactor c B₀ (w-A)

    let C := ((σ:ℂ)+1)*(lam:ℂ)*(Real.pi:ℂ)*I

    (∀ z ∈ ball (0:ℂ) τ,
      coverL H κ z^3 = -(3/4:ℂ)*Φ z) →

    w-A = ((σ*t:ℝ):ℂ)*I ∧

    T = ((σ:ℂ)*I)*
      (Real.sqrt (t*(2*S.b+t)):ℂ) ∧

    v^2 = w-A ∧
    v ∈ ball (0:ℂ) τ ∧

    c18LiteralPhi
      S.a S.b S.u S.h S.R lam e χ w =
        Φ v+C ∧

    coverL H κ v^3 =
      -(3/4:ℂ)*
        (c18LiteralPhi
          S.a S.b S.u S.h S.R lam e χ w-C) := by

  intro σ A c B₀ H κ Φ w T v C hCube

  have hσ : σ = 1 ∨ σ = -1 := by
    cases top <;> simp [σ]

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hsolve :
      2/S.R =
        1+e*(Real.log S.u+1-
          (9/4-2*Real.log 2)) := by
    simpa only [tempoSaddleC] using S.solve

  -- Both physical tips are excluded.

  have hPlus : w ≠ cartPoint S.a S.b := by
    intro E
    have J := congrArg Complex.im E
    rcases hσ with hs | hs <;>
      simp [w,exteriorPhaseRayPoint,
        hs,Complex.mul_im] at J <;>
      linarith only [J,S.b_pos,ht]

  have hMinus : w ≠ cartPoint S.a (-S.b) := by
    intro E
    have J := congrArg Complex.im E
    rcases hσ with hs | hs <;>
      simp [w,exteriorPhaseRayPoint,
        hs,Complex.mul_im] at J <;>
      linarith only [J,S.b_pos,ht]

  -- Import the actual selected-root lift.
  -- No new square-root choice.

  have hLift :=
    physicalTip_curvedRoot_lift_exact
      (a:=S.a) (u:=S.u) (h:=S.h)
      (R:=S.R) (lam:=lam) (ε:=e)
      (χ:=χ) (w:=w)
      S.b_pos hu top hPlus hMinus

  have hv : v^2 = w-A :=
    hLift.2.1

  have hLiftExact :
      Φ v =
        phaseWithRoot
          S.a S.u S.h S.R lam e w T :=
    hLift.2.2.2.1

  -- Exact signed exterior root.

  have hRoot :
      T = exteriorPhaseRoot S.a S.b σ w :=
    curvedRoot_eq_exteriorPhaseRoot_on_ray
      S.b_pos ht hσ

  have hRootValue :
      T = ((σ:ℂ)*I)*
        (Real.sqrt (t*(2*S.b+t)):ℂ) :=
    hRoot.trans
      (exteriorPhaseRoot_ray hσ S.b_pos ht.le)

  -- Actual physical radius, not tau.

  have hA0 :
      exteriorPhaseRayPoint S.a S.b σ 0 = A := by
    apply Complex.ext <;>
      simp [A,endpointPoint,
        exteriorPhaseRayPoint,Complex.mul_im]

  have hwNorm : ‖w-A‖ = t := by
    rw [← hA0]
    exact exteriorPhaseRayPoint_dist_tip hσ ht.le

  have hvBall : v ∈ ball (0:ℂ) τ := by
    have J := congrArg norm hv
    rw [norm_pow,hwNorm] at J
    rw [mem_ball_iff_norm,sub_zero]
    exact
      (sq_lt_sq₀ (norm_nonneg v) hτ.le).mp
        (J.trans_lt htτ)

  -- Signed displacement, with the opposite
  -- orientation at the lower end.

  have hOrientation :
      w-A = ((σ*t:ℝ):ℂ)*I := by
    apply Complex.ext <;>
      simp [w,A,endpointPoint,
        exteriorPhaseRayPoint,
        Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im] <;> ring

  -- Literal Mellin normalization.
  -- Reuse the audited exterior G sum.

  let p := rootSheet S.a S.u w
    (exteriorPhaseRoot S.a S.b σ w)

  let q := rootSheet S.a S.u w
    (-exteriorPhaseRoot S.a S.b σ w)

  let G := localG S.u S.h S.R lam e w p

  let Gm := orientedG
    S.u S.h S.R lam e (-1) w q

  let Vpot := physicalMellinPotential e w

  let L :=
    (orientedMellinLevel
      S.a S.u S.h S.R lam e : ℂ)

  let φ :=
    exteriorPhysicalPhase
      S.a S.b S.u S.h S.R lam e σ w

  have hGp :
      orientedG S.u S.h S.R lam e 1 w p = G := by
    simp only [orientedG,G,localG,one_mul]

  have hSum : G+Gm = Vpot+L := by
    rw [← hGp]
    exact physical_exterior_orientedG_sum_eq_mellin_potential
      (lam:=lam) (σ:=σ) (s:=t)
      hu S.h_pos S.b_pos ht.le
      hσ S.a_eq S.b_eq hsolve

  have hDiff :
      φ = G-Gm-((lam*σ*Real.pi:ℝ):ℂ)*I := by
    rw [← hGp]
    exact exteriorPhysicalPhase_eq_oriented_sub_period
      hu S.b_pos ht.le hσ

  have hPhiExt : Φ v = φ := by
    change Φ v =
      phaseWithRoot
        S.a S.u S.h S.R lam e w
        (exteriorPhaseRoot S.a S.b σ w)
    rw [hLiftExact,hRoot]

  have hG :
      c18LiteralG
        S.a S.b S.u S.h S.R lam e χ w = G := by
    unfold c18LiteralG G p
    rw [show curvedRoot S.a S.b χ w =
      exteriorPhaseRoot S.a S.b σ w from hRoot]

  have hLiteral :
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ w =
          Φ v+C := by

    unfold c18LiteralPhi c14Phase

    rw [hG,hPhiExt]

    change
      2*G-Vpot-
        calibratedMellinLevel
          S.a S.u S.h S.R lam e =
        φ+C

    rw [show calibratedMellinLevel
      S.a S.u S.h S.R lam e =
        L-(lam:ℂ)*(Real.pi:ℂ)*I from rfl]

    dsimp only [C]
    push_cast at hDiff
    linear_combination hSum-hDiff

  refine ⟨hOrientation,hRootValue,
    hv,hvBall,hLiteral,?_⟩

  rw [hLiteral,add_sub_cancel_right]

  exact hCube v hvBall

end
end Nuttall.DeficitII
