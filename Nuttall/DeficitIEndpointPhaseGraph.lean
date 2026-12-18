import Nuttall.DeficitIEndpointNegativeRay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

namespace Nuttall.DeficitI.EndpointPhaseGraph

open Complex Set Filter MeasureTheory Metric
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.PhysicalEndpointChart
open Nuttall.DeficitI.EndpointNegativeRay
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology Interval

noncomputable section

/-- Descend through the square cover away
from its branch point. -/
theorem descend_through_square
    {F Φ : ℂ → ℂ}
    {A v C : ℂ}
    (hv : v ≠ 0)
    (hd : HasDerivAt Φ (2*v^2*C) v)
    (heq :
      (fun z => F (A+z^2)) =ᶠ[𝓝 v] Φ) :
    HasDerivAt F (v*C) (A+v^2) := by

  let W : ℂ → ℂ := fun z => A+z^2

  have hWa : AnalyticAt ℂ W v :=
    analyticAt_const.add (analyticAt_id.pow 2)

  have hWd : HasDerivAt W (2*v) v := by
    simpa [W] using
      ((hasDerivAt_id' v).pow 2).const_add A

  have hWs : HasStrictDerivAt W (2*v) v := by
    rw [← hWd.deriv]
    exact hWa.hasStrictDerivAt

  have hn : 2*v ≠ 0 :=
    mul_ne_zero (by norm_num) hv

  let J := hWs.localInverse W (2*v) v hn

  have hJ0 : J (W v) = v :=
    (hWs.eventually_left_inverse hn).self_of_nhds

  have hJd :
      HasDerivAt J (2*v)⁻¹ (W v) :=
    (hWs.to_localInverse hn).hasDerivAt

  have hJlim : Tendsto J
      (𝓝 (W v)) (𝓝 v) := by
    have H := hJd.continuousAt.tendsto
    rw [hJ0] at H
    exact H

  have hright :
      ∀ᶠ z in 𝓝 (W v), W (J z) = z :=
    hWs.eventually_right_inverse hn

  have he :
      F =ᶠ[𝓝 (W v)] (fun z => Φ (J z)) := by
    filter_upwards [
      hJlim.eventually heq, hright]
      with z h₁ h₂
    change F (W (J z)) = Φ (J z) at h₁
    simpa only [h₂] using h₁

  have hΦ :
      HasDerivAt Φ (2*v^2*C) (J (W v)) := by
    rwa [hJ0]

  have H :=
    (hΦ.comp (W v) hJd).congr_of_eventuallyEq he

  have hcoef :
      (2*v^2*C)*(2*v)⁻¹ = v*C := by
    field_simp [hv] <;> ring

  rw [hcoef] at H
  exact H

/-- The derivative of the actual right-sheet
phase near the upper endpoint. -/
theorem local_right_phase_deriv
    {a b u h R lam ε : ℝ}
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ ε)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hRsum : R = u+h)
    (hlam : lam = h*(2/R+ε)) :
    ∃ ρ > 0, ∀ w : ℂ,
      ‖w-endpointPoint a b 1‖ < ρ →
      a < w.re →
      w.im ∈ Ioo (-b) b →
      HasDerivAt
        (rightLocalPhase a b u h R lam ε)
        (stripRoot a b w *
          phaseM u h R ε w) w := by

  let A := endpointPoint a b 1
  let c := 2*(A-(a:ℂ))
  let B₀ := endpointFactor b 1

  let H := endpointH c B₀
    (fun ξ => phaseM u h R ε (A+ξ))

  let Φ := physicalLocalPhase
    a u h R lam ε A c B₀

  obtain ⟨_,_,_,_,_,Z,_,_,_,
    r,hr,_,hphase,_,_,_⟩ :=
    physical_endpoint_chart
      (σ := 1) ha0 hb hu hh hR he
      (Or.inl rfl) ha hb2 hRsum hlam

  have hA :
      (A-(a:ℂ))^2 = -(b:ℂ)^2 := by
    apply Complex.ext <;>
      simp [A, endpointPoint, pow_two,
        Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im]

  have hc0 : c ≠ 0 := by
    intro E
    have H' := congrArg Complex.im E
    simp [c, A, endpointPoint,
      Complex.mul_im, Complex.sub_im] at H'
    linarith

  have hB : B₀^2 = c := by
    apply Complex.ext <;>
      simp [B₀, c, A, endpointPoint,
        endpointFactor, pow_two,
        Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt hb.le]

  have hBa :
      AnalyticAt ℂ (rootFactor c B₀) 0 := by
    rw [show rootFactor c B₀ =
      endpointH c B₀ (fun _ => 1) by
        funext z; simp [endpointH] ]
    exact endpointH_analytic analyticAt_const

  have hBR :
      ∀ᶠ ξ in 𝓝 (0:ℂ),
        0 < (rootFactor c B₀ ξ).re :=
    continuousAt_const.eventually_lt
      (Complex.continuous_re.continuousAt.comp
        hBa.continuousAt)
      (by simp [rootFactor_zero,
        B₀, endpointFactor, hb])

  have hBI :
      ∀ᶠ ξ in 𝓝 (0:ℂ),
        0 < (rootFactor c B₀ ξ).im :=
    continuousAt_const.eventually_lt
      (Complex.continuous_im.continuousAt.comp
        hBa.continuousAt)
      (by simp [rootFactor_zero,
        B₀, endpointFactor, hb])

  have hroot :
      ∀ᶠ ξ in 𝓝 (0:ℂ), 1+ξ/c ≠ 0 := by
    have hc' : ContinuousAt
        (fun ξ : ℂ => 1+ξ/c) 0 := by
      fun_prop
    have H' :=
      continuousAt_const.eventually_lt
        hc'.norm
        (by simp : (0:ℝ)<‖1+(0:ℂ)/c‖)
    exact H'.mono fun _ hz =>
      norm_pos_iff.mp hz

  have hlocal :
      ∀ᶠ ξ in 𝓝 (0:ℂ),
        0 < (rootFactor c B₀ ξ).re ∧
        0 < (rootFactor c B₀ ξ).im ∧
        1+ξ/c ≠ 0 := by
    filter_upwards [hBR,hBI,hroot]
      with ξ h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩

  obtain ⟨ρB,hρB,hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp hlocal

  refine ⟨min ρB (r^2),
    lt_min hρB (by positivity), ?_⟩

  intro w hw hx hy

  let ξ := w-A

  have hξR : 0 < ξ.re := by
    change 0 < w.re-a
    linarith

  have hξI : ξ.im < 0 := by
    change (w-A).im < 0
    rw [Complex.sub_im, show A.im = b by simp [A, endpointPoint] ]
    linarith [hy.2]

  have hW : A+ξ = w := by
    dsimp [ξ]
    ring

  obtain ⟨v,hv,hvR,hvI⟩ :=
    fourth_quadrant_sqrt hξR hξI

  have hv0 : v ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hvR
    exact (lt_irrefl _ hvR)

  have hξB : ξ ∈ ball (0:ℂ) ρB := by
    rw [mem_ball,dist_eq_norm,sub_zero]
    exact hw.trans_le (min_le_left _ _)

  have hvr : v ∈ ball (0:ℂ) r := by
    have H₁ : ‖v‖^2 = ‖ξ‖ := by
      rw [← norm_pow,hv]
    have H₂ : ‖ξ‖ < r^2 :=
      hw.trans_le (min_le_right _ _)
    rw [mem_ball,dist_eq_norm,sub_zero]
    by_contra! Hbad
    nlinarith [mul_nonneg
      (sub_nonneg.mpr Hbad)
      (add_nonneg (norm_nonneg v) hr.le)]

  -- Match the sheet on a neighborhood,
  -- not merely at the selected point.
  have hsqc : ContinuousAt
      (fun z : ℂ => z^2) v := by fun_prop

  have hyc : ContinuousAt
      (fun z : ℂ => (A+z^2).im) v := by
    fun_prop

  have hsqev :
      ∀ᶠ z in 𝓝 v,
        z^2 ∈ ball (0:ℂ) ρB :=
    hsqc.eventually_mem
      (isOpen_ball.mem_nhds
        (by simpa only [hv] using hξB))

  have hyev :
      ∀ᶠ z in 𝓝 v,
        (A+z^2).im ∈ Ioo (-b) b :=
    hyc.eventually_mem
      (isOpen_Ioo.mem_nhds
        (by simpa only [hv,hW] using hy))

  have hre :
      ∀ᶠ z in 𝓝 v, 0 < z.re :=
    continuousAt_const.eventually_lt
      Complex.continuous_re.continuousAt hvR

  have him :
      ∀ᶠ z in 𝓝 v, z.im < 0 :=
    Complex.continuous_im.continuousAt.eventually_lt continuousAt_const hvI

  have hTev :
      ∀ᶠ z in 𝓝 v,
        z*rootFactor c B₀ (z^2) =
          stripRoot a b (A+z^2) := by

    filter_upwards [hre,him,hsqev,hyev]
      with z hzR hzI hzB hzY

    obtain ⟨h₁,h₂,h₃⟩ := hball (z^2) hzB

    exact upper_lifted_root_eq
      hA rfl hc0 hB rfl hzR hzI
      h₁ h₂ h₃ hzY

  have hEq :
      (fun z => rightLocalPhase
        a b u h R lam ε (A+z^2))
        =ᶠ[𝓝 v] Φ := by

    filter_upwards [hTev] with z hz
    change rightLocalPhase
      a b u h R lam ε (A+z^2) =
      physicalLocalPhase
        a u h R lam ε A c B₀ z

    symm
    unfold physicalLocalPhase liftedG
      liftedSheet rightLocalPhase
    simp only [one_mul,neg_one_mul,
      neg_mul,← sub_eq_add_neg]
    rw [hz] <;> rfl

  have hΦd :
      HasDerivAt Φ (2*v^2*H (v^2)) v :=
    (hphase v hvr).1

  have hd :=
    descend_through_square hv0 hΦd hEq

  have hcoef :
      v*H (v^2) =
        stripRoot a b (A+v^2) *
          phaseM u h R ε (A+v^2) := by
    unfold H endpointH
    rw [← mul_assoc,hTev.self_of_nhds]

  rw [hcoef,hv,hW] at hd
  exact hd

/-- Strict monotonicity on a physical
horizontal rectangle near the upper endpoint. -/
theorem local_phase_strictMono
    {a b u h R lam ε : ℝ}
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ ε)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hRsum : R = u+h)
    (hlam : lam = h*(2/R+ε)) :
    ∃ δ > 0, δ ≤ b ∧
      ∀ y ∈ Ioo (b-δ) b,
        StrictMonoOn
          (fun x =>
            (rightLocalPhase
              a b u h R lam ε
                (cartPoint x y)).re)
          (Ioo a (a+δ)) := by

  obtain ⟨ρ,hρ,hder⟩ :=
    local_right_phase_deriv
      ha0 hb hu hh hR he
      ha hb2 hRsum hlam

  let δ := min b (ρ/3)

  have hδ : 0 < δ :=
    lt_min hb (by positivity)

  have hδb : δ ≤ b :=
    min_le_left _ _

  have hδρ : δ ≤ ρ/3 :=
    min_le_right _ _

  refine ⟨δ,hδ,hδb,?_⟩

  intro y hy

  let f : ℝ → ℝ :=
    fun x => (rightLocalPhase
      a b u h R lam ε
        (cartPoint x y)).re

  have hY : y ∈ Ioo (-b) b :=
    ⟨by linarith [hy.1],hy.2⟩

  have hd (x : ℝ) (hx : x ∈ Ioo a (a+δ)) :
      HasDerivAt f
        (stripRoot a b (cartPoint x y) *
          phaseM u h R ε
            (cartPoint x y)).re x := by

    have H :
        cartPoint x y-endpointPoint a b 1 =
          ((x-a:ℝ):ℂ) +
            Complex.I*((y-b:ℝ):ℂ) := by
      apply Complex.ext <;>
        simp [endpointPoint,cartPoint,
          Complex.sub_re,Complex.sub_im,
          Complex.mul_re,Complex.mul_im] <;>
        ring

    have hn :
        ‖cartPoint x y-endpointPoint a b 1‖
          ≤ |x-a|+|y-b| := by
      rw [H]
      calc
        _ ≤ ‖((x-a:ℝ):ℂ)‖ +
            ‖Complex.I*((y-b:ℝ):ℂ)‖ :=
          norm_add_le _ _
        _ = _ := by
          simp only [Complex.norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]

    have hsmall :
        ‖cartPoint x y-endpointPoint a b 1‖
          < ρ := by
      rw [abs_of_pos (sub_pos.mpr hx.1),
        abs_of_neg (sub_neg.mpr hy.2)] at hn
      linarith [hx.2,hy.1]

    have H' :=
      hder (cartPoint x y) hsmall
        (by simpa using hx.1)
        (by simpa using hY)

    have HC := H'.comp x
      (horizontal_hasDerivAt y x)

    have HC' :
        HasDerivAt
          (fun z : ℝ => rightLocalPhase
            a b u h R lam ε
              (cartPoint z y))
          (stripRoot a b (cartPoint x y) *
            phaseM u h R ε
              (cartPoint x y)) x := by
      simpa only [Function.comp_def,mul_one]
        using HC

    simpa only [f,Function.comp_def,
      Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x HC'

  apply strictMonoOn_of_deriv_pos
    (convex_Ioo a (a+δ))

  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt

  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hd x hx).deriv]

    exact physical_phase_re_pos
      ha0
      (by simpa using hx.1)
      (by simpa using hY)
      hu hh hR he

/-- The unique zero graph is filled by the
continuous ray. No global graph is assumed. -/
theorem zero_graph_of_ray
    {a b δ T : ℝ}
    {F : ℂ → ℝ} {γ : ℝ → ℂ}
    (hT : 0 < T)
    (h₀ : (γ 0).im = b)
    (hc : ContinuousOn γ (Icc 0 T))
    (hm : ∀ y ∈ Ioo (b-δ) b,
      StrictMonoOn
        (fun x => F (cartPoint x y))
        (Ioo a (a+δ)))
    (hγ : ∀ t ∈ Ioc 0 T,
      (γ t).re ∈ Ioo a (a+δ) ∧
      (γ t).im ∈ Ioo (b-δ) b ∧
      F (γ t) = 0) :
    (γ T).im ∈ Ioo (b-δ) b ∧
    (∀ y ∈ Ioo (γ T).im b,
      ∃! x : ℝ,
        x ∈ Ioo a (a+δ) ∧
        F (cartPoint x y) = 0) ∧
    (∀ t ∈ Ioc 0 T,
      ∀ x ∈ Ioo a (a+δ),
        F (cartPoint x (γ t).im) = 0 ↔
          x = (γ t).re) := by

  have hTdata := hγ T ⟨hT,le_rfl⟩

  have hcart (z : ℂ) :
      cartPoint z.re z.im = z := by
    apply Complex.ext <;> simp

  refine ⟨hTdata.2.1,?_,?_⟩

  · intro y hy

    have hcy : ContinuousOn
        (fun t => (γ t).im)
        (Icc 0 T) :=
      Complex.continuous_im.comp_continuousOn' hc

    have hy' :
        y ∈ Icc (γ T).im (γ 0).im := by
      rw [h₀]
      exact ⟨hy.1.le,hy.2.le⟩

    obtain ⟨t,ht,hteq⟩ :=
      intermediate_value_Icc'
        hT.le hcy hy'

    have htpos : 0 < t := by
      by_contra! H
      have ht0 : t = 0 :=
        le_antisymm H ht.1
      change (γ t).im = y at hteq
      rw [ht0,h₀] at hteq
      linarith [hy.2]

    obtain ⟨hx,hY,hzero⟩ :=
      hγ t ⟨htpos,ht.2⟩

    have hY' : y ∈ Ioo (b-δ) b := by
      rwa [← hteq]

    have hz :
        F (cartPoint (γ t).re y) = 0 := by
      rw [← hteq,hcart]
      exact hzero

    refine ⟨(γ t).re,⟨hx,hz⟩,?_⟩

    intro x h'x
    exact (hm y hY').injOn
      h'x.1 hx (h'x.2.trans hz.symm)

  · intro t ht x hx

    obtain ⟨hX,hY,hzero⟩ := hγ t ht

    have hz :
        F (cartPoint (γ t).re (γ t).im)
          = 0 := by
      rw [hcart]
      exact hzero

    constructor
    · intro heq
      exact (hm (γ t).im hY).injOn
        hx hX (heq.trans hz.symm)
    · intro heq
      rw [heq]
      exact hz

/-- The actual upper-endpoint negative ray
is precisely the local physical zero graph. -/
theorem endpoint_negative_ray_eq_phase_graph
    {a b u h R lam ε : ℝ}
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ ε)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hRsum : R = u+h)
    (hlam : lam = h*(2/R+ε)) :

    ∃ δ > 0, δ ≤ b ∧
    ∃ Z : ℂ → ℂ,
      AnalyticAt ℂ Z 0 ∧ Z 0 = 0 ∧
      ∃ T > 0,

        let γ := negativeRay
          (endpointPoint a b 1) Z

        let F := fun w =>
          (rightLocalPhase
            a b u h R lam ε w).re

        (γ T).im ∈ Ioo (b-δ) b ∧

        (∀ y ∈ Ioo (γ T).im b,
          ∃! x : ℝ,
            x ∈ Ioo a (a+δ) ∧
            F (cartPoint x y) = 0) ∧

        (∀ t ∈ Ioc 0 T,
          (γ t).re ∈ Ioo a (a+δ) ∧
          (γ t).im ∈ Ioo (b-δ) b ∧
          F (γ t) = 0) ∧

        (∀ t ∈ Ioc 0 T,
          ∀ x ∈ Ioo a (a+δ),
            F (cartPoint x (γ t).im) = 0 ↔
              x = (γ t).re) := by

  obtain ⟨δ,hδ,hδb,hmono⟩ :=
    local_phase_strictMono
      ha0 hb hu hh hR he
      ha hb2 hRsum hlam

  obtain ⟨_,_,Z,hZa,hZ0,hZd,
    η,hη,hRay⟩ :=
    physical_upper_endpoint_negative_ray
      ha0 hb hu hh hR he
      ha hb2 hRsum hlam

  let A := endpointPoint a b 1
  let γ := negativeRay A Z

  let F : ℂ → ℝ :=
    fun w => (rightLocalPhase
      a b u h R lam ε w).re

  have hγ0 : γ 0 = A := by
    simp [γ,negativeRay,hZ0]

  have hγc : ContinuousAt γ 0 :=
    hZd.continuousAt

  have htend : Tendsto
      (fun t : ℝ => -(t:ℂ))
      (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
    have H : ContinuousAt
        (fun t : ℝ => -(t:ℂ)) 0 := by
      fun_prop
    simpa using H.tendsto

  have hγev :
      ∀ᶠ t in 𝓝 (0:ℝ),
        ContinuousAt γ t := by
    filter_upwards [
      htend.eventually hZa.eventually_analyticAt]
      with t ht

    exact (negativeRay_hasDerivAt
      (A := A) (t := t)
      ht.differentiableAt.hasDerivAt).continuousAt

  have hRe :
      ∀ᶠ t in 𝓝 (0:ℝ),
        (γ t).re < a+δ := by
    apply
      (Complex.continuous_re.continuousAt.comp
        hγc).eventually_lt continuousAt_const
    change (γ 0).re < a+δ
    rw [hγ0]
    change a < a+δ
    linarith

  have hIm :
      ∀ᶠ t in 𝓝 (0:ℝ),
        b-δ < (γ t).im := by
    apply continuousAt_const.eventually_lt
      (Complex.continuous_im.continuousAt.comp
        hγc)
    change b-δ < (γ 0).im
    rw [hγ0]
    have hbA : A.im = b := by simp [A, endpointPoint]
    rw [hbA]
    linarith

  have hlocal :
      ∀ᶠ t in 𝓝 (0:ℝ),
        ContinuousAt γ t ∧
        (γ t).re < a+δ ∧
        b-δ < (γ t).im := by
    filter_upwards [hγev,hRe,hIm]
      with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩

  obtain ⟨ρ,hρ,hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp hlocal

  let T := min η ρ / 2

  have hT : 0 < T :=
    div_pos (lt_min hη hρ)
      (by norm_num)

  have hTη : T < η := by
    dsimp [T]
    linarith [min_le_left η ρ]

  have hTρ : T < ρ := by
    dsimp [T]
    linarith [min_le_right η ρ]

  have htball (t : ℝ)
      (ht : t ∈ Icc 0 T) :
      t ∈ ball (0:ℝ) ρ := by
    rw [mem_ball,Real.dist_eq,
      sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt hTρ

  have hc : ContinuousOn γ (Icc 0 T) := by
    intro t ht
    exact (hball t (htball t ht)).1.continuousWithinAt

  have hγ : ∀ t ∈ Ioc 0 T,
      (γ t).re ∈ Ioo a (a+δ) ∧
      (γ t).im ∈ Ioo (b-δ) b ∧
      F (γ t) = 0 := by

    intro t ht

    obtain ⟨_,_,hx,hy,_,_,hz⟩ :=
      hRay t ⟨ht.1,ht.2.trans_lt hTη⟩

    obtain ⟨_,hxr,hyl⟩ :=
      hball t
        (htball t ⟨ht.1.le,ht.2⟩)

    exact ⟨⟨hx,hxr⟩,
      ⟨hyl,hy.2⟩,hz⟩

  have h₀ : (γ 0).im = b := by
    rw [hγ0]
    simp [A,endpointPoint]

  obtain ⟨hY,hunique,hident⟩ :=
    zero_graph_of_ray
      hT h₀ hc hmono hγ

  exact ⟨δ,hδ,hδb,
    Z,hZa,hZ0,T,hT,
    hY,hunique,hγ,hident⟩

#print axioms descend_through_square
#print axioms local_right_phase_deriv
#print axioms local_phase_strictMono
#print axioms zero_graph_of_ray
#print axioms endpoint_negative_ray_eq_phase_graph

end

end Nuttall.DeficitI.EndpointPhaseGraph

