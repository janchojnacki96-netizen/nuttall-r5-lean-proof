import Nuttall.DeficitIPhysicalChartInwardCollar
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.EndpointPositivity
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Switch strictly inside the physical overlap.
    The lower collar uses inward depth y+b. -/
def a25LowerJoin
    (b d : ℝ) (g χ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ -b+d then g (y+b) else χ y

/-- Continuity at the actual lower join.

    Local equality is supplied by A24.
    The derivative comes from the existing
    physical inward graph certificate.

    No continuity of the central selector,
    global gluing or matching derivatives
    is assumed. -/
theorem a25_lower_join_continuous
    {a b θ η T mx my V B : ℝ}
    {γ v w : ℝ → ℂ}

    (G : PhysicalInwardGraphCertificate
      γ v w (endpointPoint a b (-1))
      (-1) T mx my V B)

    (hηG : η ≤ my*(T/2))
    (hbθ : 0 ≤ b*θ)
    (hOverlap : b*θ < η)

    (χ : ℝ → ℝ)

    (hAgree : ∀ t ∈ Ioo (b*θ) η,
      G.X t = χ (-b+t)) :

    let d := (b*θ+η)/2
    let y₀ := -b+d
    let f := a25LowerJoin b d G.X χ

    (f =ᶠ[𝓝 y₀] (fun y => G.X (y+b))) ∧
    (f =ᶠ[𝓝 y₀] χ) ∧

    ContinuousAt f y₀ ∧
    ContinuousAt χ y₀ ∧

    HasDerivAt f (G.X₁ d) y₀ ∧
    HasDerivAt χ (G.X₁ d) y₀ := by

  intro d y₀ f

  -- A strictly interior switching depth.

  have hd : d ∈ Ioo (b*θ) η := by
    dsimp [d]
    exact ⟨by linarith only [hOverlap],
      by linarith only [hOverlap]⟩

  have hdG : d ∈ Icc 0 (my*(T/2)) :=
    ⟨hbθ.trans hd.1.le,
      hd.2.le.trans hηG⟩

  have hy₀ : y₀+b = d := by
    dsimp [y₀]
    ring

  -- Physical height -> inward depth.

  have hlin :
      HasDerivAt (fun y : ℝ => y+b) 1 y₀ :=
    (hasDerivAt_id' y₀).add_const b

  have hdepth :
      Tendsto (fun y : ℝ => y+b)
        (𝓝 y₀) (𝓝 d) := by
    rw [← hy₀]
    exact hlin.continuousAt.tendsto

  have hN :
      ∀ᶠ y in 𝓝 y₀,
        y+b ∈ Ioo (b*θ) η :=
    hdepth.eventually
      (isOpen_Ioo.mem_nhds hd)

  -- The actual A24 overlap supplies
  -- ambient local equality, not just
  -- equality at the switching point.

  have hA :
      (fun y : ℝ => G.X (y+b))
        =ᶠ[𝓝 y₀] χ := by

    filter_upwards [hN] with y hy

    have J := hAgree (y+b) hy

    rw [show -b+(y+b) = y by ring] at J

    exact J

  -- The switched selector has exactly
  -- the same germ as the physical collar.

  have hE :
      f =ᶠ[𝓝 y₀]
        (fun y => G.X (y+b)) := by

    filter_upwards [hA] with y hy

    by_cases H : y ≤ -b+d

    · simp [f,a25LowerJoin,H]

    · simpa [f,a25LowerJoin,H]
        using hy.symm

  -- Full derivative of the actual
  -- physical collar at the switch.

  have hG' :
      HasDerivAt G.X (G.X₁ d) (y₀+b) := by
    rw [hy₀]
    exact (G.first d hdG).1

  have hBase :
      HasDerivAt
        (fun y : ℝ => G.X (y+b))
        (G.X₁ d) y₀ := by

    simpa only [Function.comp_def,mul_one]
      using hG'.comp y₀ hlin

  -- Transport regularity through
  -- the proved local equalities.

  have hJoinD :
      HasDerivAt f (G.X₁ d) y₀ :=
    hBase.congr_of_eventuallyEq hE

  have hCentralD :
      HasDerivAt χ (G.X₁ d) y₀ :=
    hBase.congr_of_eventuallyEq hA.symm

  exact ⟨hE,hE.trans hA,
    hJoinD.continuousAt,
    hCentralD.continuousAt,
    hJoinD,hCentralD⟩

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.a25_lower_join_continuous
