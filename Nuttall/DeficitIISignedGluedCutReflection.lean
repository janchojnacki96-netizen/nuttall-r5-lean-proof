import Nuttall.DeficitIISignedUniformCommonCutData
import Nuttall.DeficitIPhysicalCanonicalInverseReflectionCommonBall
import Nuttall.DeficitIOuterReflection
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.OuterReflection
open scoped Topology ComplexConjugate

noncomputable section

abbrev d66H {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (σ : ℝ) : ℂ → ℂ :=
  let A := endpointPoint S.a S.b σ
  endpointH
    (2*(A-(S.a:ℂ)))
    (endpointFactor S.b σ)
    (fun ξ => phaseM S.u S.h S.R e (A+ξ))

abbrev d66Chart {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (σ : ℝ) : ℂ → ℂ :=
  chartL (d66H S σ)
    ((σ:ℂ)*(Real.pi:ℂ)*I)

/-- Signed version of the existing physical
forward-chart reflection.

A19 replaces the obsolete assumption 0 ≤ a. -/
theorem d66_signed_forward_reflection
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e) :

    ∀ᶠ x in 𝓝 (0:ℂ),

      d66Chart S (-1) (conj x) =
        conj (d66Chart S 1 x) := by

  let A := endpointPoint S.a S.b 1
  let C := 2*(A-(S.a:ℂ))
  let H := d66H S 1

  have hInput :=
    a19_signed_endpoint_input
      S he he1 hbudget
      (show (1:ℝ) = 1 ∨ (1:ℝ) = -1
        from Or.inl rfl)

  have hM :
      AnalyticAt ℂ
        (fun ξ => phaseM S.u S.h S.R e
          (A+ξ)) 0 :=
    hInput.1 0
      (mem_ball_self (by norm_num))

  have hHan : AnalyticAt ℂ H 0 :=
    endpointH_analytic hM

  have hH0 : 0 < (H 0).re := by
    exact
      (show (0:ℝ) < 2/27 by norm_num).trans_le
        hInput.2.2.2.2

  have hQ0 : 0 < (chartQ H 0).re := by

    rw [chartQ_zero,
      show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re]

    exact div_pos hH0 (by norm_num)

  have hQan :
      AnalyticAt ℂ (chartQ H) 0 :=
    analyticAt_const.mul (radialJ_analytic hHan)

  have hQre :
      ContinuousAt
        (fun x => (chartQ H x).re) (0:ℂ) :=
    Complex.continuous_re.continuousAt.comp
      hQan.continuousAt

  have hQ :
      ∀ᶠ x in 𝓝 (0:ℂ),
        0 < (chartQ H x).re :=
    continuousAt_const.eventually_lt hQre hQ0

  have hA : A.im = S.b := by
    simp [A,endpointPoint]

  have hC : C ≠ 0 := by
    intro hz

    have J := congrArg Complex.im hz

    simp [C,Complex.mul_im,
      Complex.sub_im,hA] at J

    linarith only [J,S.b_pos]

  have hCn : 0 < ‖C‖ :=
    norm_pos_iff.mpr hC

  filter_upwards [
    ball_mem_nhds (0:ℂ) hCn,hQ]
    with x hx hqx

  have hxn : ‖x‖ < ‖C‖ := by
    simpa only [mem_ball,dist_zero_right]
      using hx

  -- Existing principal-root slit guard.
  have hRoot (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :

      0 < (1+((t:ℂ)^2*x)/C).re := by

    have ht' : ‖(t:ℂ)^2‖ ≤ 1 := by

      rw [norm_pow,Complex.norm_real,
        Real.norm_eq_abs,
        abs_of_nonneg ht.1]

      nlinarith only [ht.1,ht.2,
        mul_nonneg ht.1
          (sub_nonneg.mpr ht.2)]

    let z := ((t:ℂ)^2*x)/C

    have hn : ‖z‖ < 1 := by

      dsimp only [z]

      rw [norm_div,norm_mul]

      apply (div_lt_iff₀ hCn).mpr

      rw [one_mul]

      exact
        (mul_le_of_le_one_left
          (norm_nonneg _) ht').trans_lt hxn

    have hre := Complex.abs_re_le_norm z
    have hab := neg_le_abs z.re

    change 0 < (1+z).re

    rw [Complex.add_re,Complex.one_re]

    linarith only [hn,hre,hab]

  have J :=
    physical_endpoint_chart_height_reflection
      S.a S.b S.u S.h S.R e x
      hRoot hqx

  simpa [d66Chart,d66H,
    A,C,H,neg_mul] using J

/-- Identify the horizontal coordinates of
the TWO supplied A41 endpoint certificates.

No inverse or inward graph is selected anew. -/
theorem d66_same_inward_collars
    {e lam r s dlo dhi K T mx my V B η : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)
    (hr : 0 < r)
    (hs : 0 < s)
    (hT : 0 < T)
    (hTs : T ≤ s/2)
    (hη : η ≤ my*(T/2))

    (Dlo : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1))
      (d66Chart S (-1)) r s dlo dhi K)

    (Dhi : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1)
      (d66Chart S 1) r s dlo dhi K)

    (Glo : PhysicalInwardGraphCertificate
      (fun t => Dlo.Z (-(t:ℂ)))
      (fun t => -Dlo.Z₁ (-(t:ℂ)))
      (fun t => Dlo.Z₂ (-(t:ℂ)))
      (endpointPoint S.a S.b (-1))
      (-1) T mx my V B)

    (Ghi : PhysicalInwardGraphCertificate
      (fun t => Dhi.Z (-(t:ℂ)))
      (fun t => -Dhi.Z₁ (-(t:ℂ)))
      (fun t => Dhi.Z₂ (-(t:ℂ)))
      (endpointPoint S.a S.b 1)
      1 T mx my V B) :

    ∀ t ∈ Icc 0 η,
      Glo.X t = Ghi.X t := by

  have hA :
      endpointPoint S.a S.b (-1) =
        conj (endpointPoint S.a S.b 1) := by

    apply Complex.ext <;>
      simp [endpointPoint]

  let Dlo' :
      PhysicalEndpointInverseCertificate
        (conj (endpointPoint S.a S.b 1))
        (d66Chart S (-1))
        r s dlo dhi K :=
    hA ▸ Dlo

  have projectCast
      {U V : ℂ}
      (hUV : U = V)
      {L : ℂ → ℂ}
      (D : PhysicalEndpointInverseCertificate
        U L r s dlo dhi K) :

      ((hUV ▸ D :
        PhysicalEndpointInverseCertificate
          V L r s dlo dhi K)).Z = D.Z := by

    cases hUV
    rfl

  have hZEq (x : ℂ) :
      Dlo'.Z x = Dlo.Z x :=
    congrFun (projectCast hA Dlo) x

  -- Existing inverse uniqueness near zero.
  have hNear :=
    physicalEndpointInverse_height_reflection_eventually
      Dhi Dlo' hs hs hr
      (d66_signed_forward_reflection
        S he he1 hbudget)

  have hNear' :
      ∀ᶠ x in 𝓝 (0:ℂ),
        Dlo.Z (conj x) =
          conj (Dhi.Z x) := by

    filter_upwards [hNear] with x hx

    exact (hZEq (conj x)).symm.trans hx

  -- Extend to the actual common inverse disk.
  have hRef :=
    physicalEndpointInverse_reflection_on_common_ball
      Dhi Dlo hs hNear'

  intro t ht

  have ht' : t ∈ Icc 0 (my*(T/2)) :=
    ⟨ht.1,ht.2.trans hη⟩

  let k := Ghi.index t

  have hk : k ∈ Icc 0 (T/2) :=
    Ghi.index_mem t ht'

  have hkBall :
      -(k:ℂ) ∈ ball (0:ℂ) s := by

    rw [mem_ball,dist_zero_right,
      norm_neg,
      Complex.norm_of_nonneg hk.1]

    linarith only [hk.2,hTs,hs]

  have hMatch :
      Dlo.Z (-(k:ℂ)) =
        conj (Dhi.Z (-(k:ℂ))) := by

    simpa only [map_neg,Complex.conj_ofReal]
      using hRef _ hkBall

  have hUpIm :
      (Dhi.Z (-(k:ℂ))).im = S.b-t := by

    have J := congrArg Complex.im
      (Ghi.point t ht')

    simpa [k,endpointPoint,
      Complex.add_im,Complex.mul_im] using J

  -- The reflected point has exactly the
  -- same inward height, not just nearby height.
  have hLoHeight :

      physicalInwardHeight
        (fun u : ℝ => Dlo.Z (-(u:ℂ)))
        (endpointPoint S.a S.b (-1))
        (-1) k = t := by

    unfold physicalInwardHeight

    dsimp only
    rw [hMatch,Complex.conj_im,hUpIm]

    simp [endpointPoint] <;> ring

  have hkOpen : k ∈ Ioo (-T) T :=

    ⟨by linarith only [hk.1,hT],
     by linarith only [hk.2,hT]⟩

  -- Uniqueness of the actual height inverse.
  have hIdx := Glo.left k hkOpen

  rw [hLoHeight] at hIdx

  have hLoRe :
      (Dlo.Z (-(Glo.index t:ℂ))).re =
        Glo.X t := by

    have J := congrArg Complex.re
      (Glo.point t ht')

    simpa [Complex.add_re,Complex.mul_re]
      using J

  have hUpRe :
      (Dhi.Z (-(k:ℂ))).re = Ghi.X t := by

    have J := congrArg Complex.re
      (Ghi.point t ht')

    simpa [k,Complex.add_re,Complex.mul_re]
      using J

  rw [hIdx,hMatch,Complex.conj_re,hUpRe]
    at hLoRe

  exact hLoRe.symm

/-- Reflection of the SAME A42 glued selector.

The central part uses A33 uniqueness.
The endpoint parts use d66_same_inward_collars.
All equalities are on the original overlaps. -/
theorem d66_glued_cut_even
    {e lam ℓ X θ η : ℝ}
    (S : TempoA16Saddle e lam)
    (f χ glo ghi : ℝ → ℝ)
    (hθ1 : θ < 1)
    (hOverlap : S.b*θ < η)

    (hPair :
      ∀ t ∈ Icc 0 η, glo t = ghi t)

    (hCollars :
      ∀ t ∈ Ico 0 η,
        f (-S.b+t) = glo t ∧
        f (S.b-t) = ghi t)

    (hCentralEq :
      EqOn f χ
        (Ioo (-(S.b*(1-θ)))
             (S.b*(1-θ))))

    (hUnique :
      ∀ y ∈ Ioo (-(S.b*(1-θ)))
                  (S.b*(1-θ)),

        ∃! x : ℝ,
          x ∈ Ioo ℓ X ∧
          boundaryRePhase
            S.a S.b S.u S.h S.R lam e
            x y = 0)

    (hχ :
      ∀ y ∈ Ioo (-(S.b*(1-θ)))
                  (S.b*(1-θ)),

        χ y ∈ Ioo ℓ X ∧
        boundaryRePhase
          S.a S.b S.u S.h S.R lam e
          (χ y) y = 0)

    (hθ : 0 < θ) :

    ∀ y ∈ Icc (-S.b) S.b,
      f (-y) = f y := by

  let c := S.b*(1-θ)

  have hc : 0 < c :=
    mul_pos S.b_pos (sub_pos.mpr hθ1)

  have hcb : c < S.b := by

    have J := mul_pos S.b_pos hθ

    dsimp [c]

    nlinarith only [J]

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hCentral (y : ℝ)
      (hy : y ∈ Ioo (-c) c) :

      f (-y) = f y := by

    have hny : -y ∈ Ioo (-c) c :=

      ⟨by linarith only [hy.2],
       by linarith only [hy.1]⟩

    have hstrip : y ∈ Ioo (-S.b) S.b :=

      ⟨by linarith only [hy.1,hcb],
       by linarith only [hy.2,hcb]⟩

    have hPhase :
        boundaryRePhase
          S.a S.b S.u S.h S.R lam e
          (χ y) (-y) = 0 :=

      (boundaryRePhase_even_height
        hu S.b_pos hstrip).trans
          (hχ y hy).2

    obtain ⟨x,_,hUniq⟩ :=
      hUnique (-y) hny

    have hEven : χ (-y) = χ y :=

      (hUniq (χ (-y)) (hχ (-y) hny)).trans

        (hUniq (χ y)
          ⟨(hχ y hy).1,hPhase⟩).symm

    exact (hCentralEq hny).trans
      (hEven.trans (hCentralEq hy).symm)

  have hNonneg (y : ℝ)
      (hy0 : 0 ≤ y)
      (hyb : y ≤ S.b) :

      f (-y) = f y := by

    by_cases h : y < c

    · exact hCentral y
        ⟨by linarith only [hc,hy0],h⟩

    · let t := S.b-y

      have ht : t ∈ Ico 0 η := by

        refine ⟨sub_nonneg.mpr hyb,?_⟩

        have J := le_of_not_gt h

        dsimp [c] at J

        dsimp [t]

        nlinarith only [J,hOverlap]

      obtain ⟨hlo,hhi⟩ :=
        hCollars t ht

      have hLow : -S.b+t = -y := by
        dsimp [t]
        ring

      have hHigh : S.b-t = y := by
        dsimp [t]
        ring

      rw [hLow] at hlo
      rw [hHigh] at hhi

      exact hlo.trans
        ((hPair t ⟨ht.1,ht.2.le⟩).trans
          hhi.symm)

  intro y hy

  by_cases h : 0 ≤ y

  · exact hNonneg y h hy.2

  · have J :=
      hNonneg (-y)
        (by linarith only [h])
        (by linarith only [hy.1])

    simpa only [neg_neg] using J.symm

end
end Nuttall.DeficitII
