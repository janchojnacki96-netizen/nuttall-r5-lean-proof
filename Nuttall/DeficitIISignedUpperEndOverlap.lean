import Nuttall.DeficitIRightStripGlobalGraphEnds
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraphEnds

noncomputable section

set_option autoImplicit false

/-- The actual upper negative-ray graph has
    the literal zero phase level and quantitative
    horizontal bounds.

    The cube identity is A21.
    The inward graph and chart equation are A22.

    No assumption a >= 0. -/
theorem a23_upper_end_receipt
    {a b u h R lam e T mx my V B η τ : ℝ}
    {γ v w : ℝ → ℂ}
    (hb : 0 < b)
    (hmx : 0 < mx)
    (hmy : 0 < my)
    (hV : 0 < V)
    (hτ : 0 < τ)
    (hηb : η ≤ b)
    (hηG : η ≤ my*(T/2))
    (hηr : η ≤ τ^2/(2*(1+V/my)))
    (G : PhysicalInwardGraphCertificate
      γ v w (endpointPoint a b 1)
      1 T mx my V B)
    (hγ0 : γ 0 = endpointPoint a b 1) :

    let A := endpointPoint a b 1
    let c := 2*(A-(a:ℂ))
    let B₀ := endpointFactor b 1

    let H := endpointH c B₀
      (fun ξ => phaseM u h R e (A+ξ))

    let κ := (1:ℂ)*(Real.pi:ℂ)*I

    let Φ := physicalLocalPhase
      a u h R lam e A c B₀

    (∀ z ∈ ball (0:ℂ) τ,
      coverL H κ z^3 = -(3/4:ℂ)*Φ z) →

    (∀ t ∈ Icc 0 (my*(T/2)),
      chartL H κ (γ (G.index t)-A) =
        -(G.index t:ℂ)) →

    ∀ t ∈ Icc 0 η,

      a+(mx/V)*t ≤ G.X t ∧
      G.X t ≤ a+(V/my)*t ∧

      boundaryRePhase
        a b u h R lam e
        (G.X t) (b-t) = 0 := by

  intro A c B₀ H κ Φ hCube hChart t ht

  have hAS := G.horizontal_zero
  change G.X 0 = a at hAS

  -- The tip itself has exactly zero real phase.

  by_cases ht0 : t = 0

  · subst t
    refine ⟨by simp [hAS],by simp [hAS],?_⟩

    simpa only [hAS,sub_zero,one_mul] using
      (boundaryRePhase_tip
        (a:=a) (b:=b) (u:=u) (h:=h)
        (R:=R) (lam:=lam) (ε:=e)
        1 (Or.inl rfl))

  have htpos : 0 < t :=
    lt_of_le_of_ne ht.1 (Ne.symm ht0)

  have htG : t ∈ Icc 0 (my*(T/2)) :=
    ⟨ht.1,ht.2.trans hηG⟩

  -- Both horizontal bounds are consequences
  -- of the genuine inward graph certificate.

  have HD (z : ℝ) (hz : z ∈ Icc 0 t) :
      HasDerivAt G.X (G.X₁ z) z ∧
      mx/V ≤ G.X₁ z ∧
      G.X₁ z ≤ V/my := by

    have J :=
      G.first z ⟨hz.1,hz.2.trans htG.2⟩

    exact ⟨J.1,J.2.2.1,J.2.2.2⟩

  have hcont : ContinuousOn G.X (Icc 0 t) :=
    fun z hz =>
      (HD z hz).1.continuousAt.continuousWithinAt

  have hdiff :
      DifferentiableOn ℝ G.X
        (interior (Icc 0 t)) :=
    fun z hz =>
      (HD z (interior_subset hz)).1.
        differentiableAt.differentiableWithinAt

  have hLo :
      (mx/V)*t ≤ G.X t-a := by

    have J :=
      (convex_Icc (0:ℝ) t).
        mul_sub_le_image_sub_of_le_deriv
          hcont hdiff
          (fun z hz => by
            have D := HD z (interior_subset hz)
            rw [D.1.deriv]
            exact D.2.1)
          0 (left_mem_Icc.mpr ht.1)
          t (right_mem_Icc.mpr ht.1)
          ht.1

    simpa only [sub_zero,hAS] using J

  have hUp :
      G.X t-a ≤ (V/my)*t := by

    have J :=
      (convex_Icc (0:ℝ) t).
        image_sub_le_mul_sub_of_deriv_le
          hcont hdiff
          (C:=V/my)
          (fun z hz => by
            have D := HD z (interior_subset hz)
            rw [D.1.deriv]
            exact D.2.2)
          0 (left_mem_Icc.mpr ht.1)
          t (right_mem_Icc.mpr ht.1)
          ht.1

    simpa only [sub_zero,hAS] using J

  have hx : a < G.X t := by
    have J := mul_pos (div_pos hmx hV) htpos
    linarith only [J,hLo]

  -- The selected chart parameter is strictly positive.

  have hidx : 0 < G.index t := by

    refine lt_of_le_of_ne
      (G.index_mem t htG).1 ?_

    intro E

    have J := G.right t htG

    rw [← E] at J
    unfold physicalInwardHeight at J
    rw [hγ0,sub_self,mul_zero] at J

    linarith only [J,htpos]

  -- Exact physical point, not a new curve.

  let z := γ (G.index t)

  have hAi : A.im = b := by
    simp [A,endpointPoint]

  have hZ :
      z = cartPoint (G.X t) (b-t) := by

    have J := G.point t htG

    change
      z = (G.X t:ℂ)+
        ((A.im-1*t:ℝ):ℂ)*I at J

    rw [hAi,one_mul] at J

    simpa only [cartPoint,mul_comm I]
      using J

  have hy : b-t ∈ Ioo (-b) b := by
    constructor <;>
      linarith only [hb,htpos,ht.2,hηb]

  -- Keep the physical radius τ², not τ.

  have hwA :
      z-A =
        ((G.X t-a:ℝ):ℂ)+
          ((-t:ℝ):ℂ)*I := by

    rw [hZ]

    apply Complex.ext <;>
      simp [A,endpointPoint,
        Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im] <;>
      ring

  have hdist₀ :
      ‖z-A‖ ≤ (1+V/my)*t := by

    rw [hwA]

    apply (norm_add_le ..).trans

    simp only [norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs]

    rw [abs_of_pos (sub_pos.mpr hx),
      abs_neg,abs_of_pos htpos]

    nlinarith only [hUp]

  have hroom :=
    (le_div_iff₀
      (show 0 < 2*(1+V/my) by positivity)).mp
      (ht.2.trans hηr)

  have hdist : ‖z-A‖ < τ^2 := by
    nlinarith only [
      hdist₀,hroom,sq_pos_of_pos hτ]

  -- A21 + A22: exact zero of the literal
  -- right-strip real phase.

  have hPhase :=
    negative_chart_imp_rightStrip
      (a:=a) (u:=u) (h:=h)
      (R:=R) (lam:=lam) (ε:=e)
      (σ:=1) (w:=z)
      hb (Or.inl rfl) hτ hidx
      (show z.im ∈ Ioo (-b) b by
        rw [hZ,cartPoint_im]
        exact hy)
      hCube hdist (hChart t htG)

  rw [hZ] at hPhase

  exact ⟨
    by linarith only [hLo],
    by linarith only [hUp],
    hPhase⟩

/-- Glue the actual upper end to the central
    selector using only uniqueness in the same
    positive rectangle.

    The first premise is supplied by A23 above.
    The last two are the precise A18 interface. -/
theorem a23_upper_overlap
    {a b u h R lam e η ℓ X θ m L : ℝ}
    {g χ : ℝ → ℝ}
    (hb : 0 < b)
    (hθ : 0 < θ)
    (hθ1 : θ < 1)
    (hηb : η ≤ b)
    (hOverlap : b*θ < η)
    (hm : 0 < m)
    (hL : 0 < L)
    (hℓ : ℓ ≤ a+m*(b*θ))
    (hX : a+L*η ≤ X)

    (hEnd : ∀ t ∈ Icc 0 η,
      a+m*t ≤ g t ∧
      g t ≤ a+L*t ∧
      boundaryRePhase
        a b u h R lam e (g t) (b-t) = 0)

    (hUnique : ∀ y ∈
        Ioo (-(b*(1-θ))) (b*(1-θ)),
      ∃! x : ℝ,
        x ∈ Ioo ℓ X ∧
        boundaryRePhase
          a b u h R lam e x y = 0)

    (hχ : ∀ y ∈
        Ioo (-(b*(1-θ))) (b*(1-θ)),
      χ y ∈ Ioo ℓ X ∧
      boundaryRePhase
        a b u h R lam e (χ y) y = 0) :

    (Ioo (b*θ) η).Nonempty ∧

    ∀ t ∈ Ioo (b*θ) η,
      g t ∈ Ioo ℓ X ∧
      g t = χ (b-t) := by

  refine ⟨?_,?_⟩

  -- The common open strip is genuinely nonempty.

  · exact ⟨(b*θ+η)/2,
      ⟨by linarith only [hOverlap],
       by linarith only [hOverlap]⟩⟩

  intro t ht

  have ht0 : 0 < t :=
    (mul_pos hb hθ).trans ht.1

  have E := hEnd t ⟨ht0.le,ht.2.le⟩

  have hleft := mul_lt_mul_of_pos_left ht.1 hm
  have hright := mul_lt_mul_of_pos_left ht.2 hL

  have hx : g t ∈ Ioo ℓ X := by
    exact ⟨
      by linarith only [hleft,hℓ,E.1],
      by linarith only [hright,hX,E.2.1]⟩

  have hy :
      b-t ∈ Ioo
        (-(b*(1-θ))) (b*(1-θ)) := by

    constructor

    · have J := mul_pos hb (sub_pos.mpr hθ1)
      linarith only [J,ht.2,hηb]

    · nlinarith only [ht.1]

  obtain ⟨x₀,_,hU⟩ := hUnique (b-t) hy

  have hg : g t = x₀ :=
    hU _ ⟨hx,E.2.2⟩

  have hc : χ (b-t) = x₀ :=
    hU _ (hχ (b-t) hy)

  exact ⟨hx,hg.trans hc.symm⟩

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.a23_upper_end_receipt
#print axioms Nuttall.DeficitII.a23_upper_overlap
