import Nuttall.DeficitIISignedEndpointMultiplier
import Nuttall.DeficitIPhysicalChartInwardCollar
import Nuttall.DeficitIPhysicalChartOutwardAxis
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- Uniform orientation of both actual signed
    negative rays, followed by the existing
    quantitative inward graph constructor.

    No assumption a >= 0.
    No new inverse and no assumed phase zero graph. -/
theorem a22_signed_inward_graph
    {e lam σ r s dlo dhi K : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)
    (hσ : σ = 1 ∨ σ = -1)
    (hs : 0 < s)
    (hdlo : 0 < dlo)
    (hdhi : 0 < dhi)
    (hK : 0 ≤ K) :

    let A := endpointPoint S.a S.b σ
    let B₀ := endpointFactor S.b σ

    let M := phaseM S.u S.h S.R e A

    let H := endpointH
      (2*(A-(S.a:ℂ))) B₀
      (fun z => phaseM S.u S.h S.R e (A+z))

    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let L := chartL H κ
    let o := (σ:ℂ)*I
    let θ := -σ*Complex.arg M

    let μ : ℝ := 1/486

    let T := physicalInwardRadius s dlo dhi K μ
    let B := physicalInwardAccel dlo K
    let V := ((8/9:ℝ)*dlo)⁻¹

    ∀ D : PhysicalEndpointInverseCertificate
      A L r s dlo dhi K,

      0 < θ ∧
      θ ≤ Real.pi/2 ∧
      μ ≤ Real.sin (2*θ/3) ∧

      D.Z₁ 0 =
        (‖D.Z₁ 0‖:ℂ) *
          (o*Complex.exp
            (((σ*(2*θ/3):ℝ):ℂ)*I)) ∧

      μ*‖D.Z₁ 0‖ ≤ (-D.Z₁ 0).re ∧
      μ*dhi⁻¹ ≤ (-D.Z₁ 0).re ∧

      ‖D.Z₁ 0‖/2 ≤
        ((starRingEnd ℂ) (-o)*(-D.Z₁ 0)).re ∧

      0 < (dhi⁻¹/4)*(T/2) ∧

      ∃ G : PhysicalInwardGraphCertificate
        (fun t => D.Z (-(t:ℂ)))
        (fun t => -D.Z₁ (-(t:ℂ)))
        (fun t => D.Z₂ (-(t:ℂ)))
        A σ T (μ*dhi⁻¹/2) (dhi⁻¹/4) V B,

      ∀ y ∈ Icc 0 ((dhi⁻¹/4)*(T/2)),
        L (D.Z (-(G.index y:ℂ))-A) =
          -(G.index y:ℂ) := by

  intro A B₀ M H κ L o θ μ T B V D

  -- A19a: literal multiplier bounds at this tip.

  obtain ⟨hm,hmb,hRe,hIm,hH₀⟩ :=
    a19_signed_endpoint_input
      S he he1 hbudget hσ

  have hR : 0 < S.R := by
    linarith [S.R_box.1]

  have hMre : 0 ≤ M.re := by
    have J :
        e/(64*(1+S.b)) ≤ M.re := by
      simpa only [M,add_zero] using hRe
    exact (by positivity :
      0 ≤ e/(64*(1+S.b))).trans J

  have hMi : (2/27:ℝ) ≤ -σ*M.im := by
    simpa only [M,add_zero] using hIm

  have hMi₀ : 0 < -σ*M.im :=
    (by norm_num : (0:ℝ) < 2/27).trans_le hMi

  have hMne : M ≠ 0 := by
    intro E
    rw [E,Complex.zero_im,mul_zero] at hMi₀
    exact (lt_irrefl _ hMi₀)

  have hMpos : 0 < ‖M‖ :=
    norm_pos_iff.mpr hMne

  have hMbound : ‖M‖ ≤ 24 := by
    have J : ‖M‖ ≤ 8*(2/S.R+e) := by
      simpa only [M,add_zero] using
        hmb 0 (mem_ball_self
          (by norm_num : (0:ℝ) < 1/16))

    have htwo : 2/S.R ≤ 2 :=
      (div_le_iff₀ hR).2
        (by linarith [S.R_box.1])

    linarith only [J,htwo,he1]

  -- Argument of the literal multiplier.

  obtain ⟨hθ₀,hθ,hMArg⟩ :=
    physicalArg_signed_bounds
      hσ hMre hMi₀

  obtain ⟨hBne,hBArg⟩ :=
    physicalArg_endpointFactor
      S.b_pos hσ

  -- Exact literal chart coefficient at the tip.
  -- No inference of arguments from norm bounds.

  have hHval : H 0 = B₀*M := by
    simp [H,M,endpointH,rootFactor_zero]

  have hArgSum :
      Complex.arg B₀+Complex.arg M ∈
        Ioc (-Real.pi) Real.pi := by

    rw [hBArg,hMArg]

    rcases hσ with E | E <;>
      rw [E] <;>
      constructor <;>
      linarith only [Real.pi_pos,hθ₀,hθ]

  have hQarg :
      Complex.arg (chartQ H 0) =
        σ*(Real.pi/4-θ) := by

    rw [chartQ_zero,hHval,div_eq_mul_inv,
      show (2:ℂ)⁻¹ =
        ((1/2:ℝ):ℂ) by push_cast; ring,
      Complex.arg_mul_real
        (by norm_num) (B₀*M),
      Complex.arg_mul hBne hMne hArgSum,
      hBArg,hMArg]

    ring

  -- Recover only the forward derivative identity.
  -- The inverse D is already supplied by A20.

  have hHa : AnalyticAt ℂ H 0 :=
    endpointH_analytic
      (hm 0 (mem_ball_self
        (by norm_num : (0:ℝ) < 1/16)))

  have hHpos : 0 < (H 0).re :=
    (by norm_num : (0:ℝ) < 2/27).trans_le hH₀

  obtain ⟨_,_,hLd,_⟩ :=
    endpoint_chart_local κ hHa hHpos

  have hZ :
      D.Z₁ 0 =
        (Complex.exp
          ((Complex.log (chartQ H 0)-κ)/3)^2)⁻¹ := by

    rw [D.centerDerivative]

    change (deriv (chartL H κ) 0)⁻¹ = _

    rw [hLd.deriv] <;> rfl

  -- Existing Part I polar-axis theorem.

  obtain ⟨_,_,hpolar₀,hproj₀⟩ :=
    physicalAxis_of_q_arg
      hσ hθ₀.le hθ hQarg

  have hpolar :
      D.Z₁ 0 =
        (‖D.Z₁ 0‖:ℂ) *
          (o*Complex.exp
            (((σ*(2*θ/3):ℝ):ℂ)*I)) := by
    rw [hZ]
    exact hpolar₀

  have hproj :
      ‖D.Z₁ 0‖/2 ≤
        ((starRingEnd ℂ) o*D.Z₁ 0).re := by
    rw [hZ]
    exact hproj₀

  -- Uniform horizontal margin.

  have hsin :
      Real.sin θ =
        (-σ*M.im)/‖M‖ := by

    rcases hσ with E | E <;>
      simp [θ,E,Real.sin_neg,
        Complex.sin_arg,neg_div]

  have hsinlow : (1/324:ℝ) ≤ Real.sin θ := by

    rw [hsin]

    calc
      (1/324:ℝ) = (2/27)/24 := by norm_num
      _ ≤ _ :=
        div_le_div₀
          hMi₀.le hMi hMpos hMbound

  have hconc :
      (2/3)*Real.sin θ ≤
        Real.sin (2*θ/3) := by

    have J :=
      strictConcaveOn_sin_Icc.concaveOn.2
        (show (0:ℝ) ∈ Icc 0 Real.pi from
          ⟨le_rfl,Real.pi_pos.le⟩)
        (show θ ∈ Icc 0 Real.pi from
          ⟨hθ₀.le,
            by linarith only [hθ,Real.pi_pos]⟩)
        (show (0:ℝ) ≤ 1/3 by norm_num)
        (show (0:ℝ) ≤ 2/3 by norm_num)
        (show (1/3:ℝ)+2/3 = 1 by norm_num)

    simp only [smul_eq_mul,mul_zero,
      zero_add,Real.sin_zero] at J

    convert J using 1
    congr 1
    ring

  have hμ : 0 < μ := by
    norm_num [μ]

  have hMargin :
      μ ≤ Real.sin (2*θ/3) := by

    calc
      μ = (2/3)*(1/324:ℝ) := by norm_num [μ]
      _ ≤ (2/3)*Real.sin θ :=
        mul_le_mul_of_nonneg_left
          hsinlow (by norm_num)
      _ ≤ _ := hconc

  have hxExact :=
    physicalAxis_negative_re
      (V:=D.Z₁ 0) hσ hpolar

  have hrel :
      μ*‖D.Z₁ 0‖ ≤ (-D.Z₁ 0).re := by

    rw [hxExact,mul_comm μ]

    exact mul_le_mul_of_nonneg_left
      hMargin (norm_nonneg _)

  have hx :
      μ*dhi⁻¹ ≤ (-D.Z₁ 0).re :=
    (mul_le_mul_of_nonneg_left
      D.centerSpeedLower hμ.le).trans hrel

  have hy :
      ‖D.Z₁ 0‖/2 ≤
        ((starRingEnd ℂ) (-o)*(-D.Z₁ 0)).re := by

    simpa only [map_neg,neg_mul_neg]
      using hproj

  -- Common positive inward depth.

  have hT : 0 < T := by
    unfold T physicalInwardRadius
      physicalInwardAccel
    positivity

  have hDepth :
      0 < (dhi⁻¹/4)*(T/2) := by
    positivity

  -- Existing actual graph constructor.
  -- Its curve is precisely D.Z(-t).

  refine ⟨hθ₀,hθ,hMargin,hpolar,
    hrel,hx,hy,hDepth,?_⟩

  exact
    physicalEndpointInverseCertificate_inward_graph
      (μ:=μ) D hs hdlo hdhi hK hμ hσ hx hy

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.a22_signed_inward_graph
