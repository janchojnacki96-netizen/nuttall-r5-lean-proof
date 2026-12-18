import Nuttall.DeficitICauchyEndpointAngularProfile
import Nuttall.DeficitIMellinActualNativeCollarHNormalJump
import Nuttall.DeficitIPhysicalUpperVerticalGSum

/-! Ordinary local trace transfer to the one actual angular profile.
The normal, chart, upper gauge, coefficient vector and outer model
are fixed throughout. Only strict interior guards are used; exact
seam radii are not given extra trace claims. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology Matrix

set_option autoImplicit false

def d8EndpointUpperLevelH (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ)
    (c : Fin p → ℂ) (A : ℂ) (L : ℂ → ℂ) (label : ℂ → Option Bool) (w : ℂ) : D8Row :=
  d8ActualMellinLipRawRow q p a b u h R lam d ε χ c
    (upperVerticalGConstant a u h R lam ε) (label (L (w-A))) w

private theorem endpointProfile_chart_normal_tendsto
    {w A v : ℂ} {L : ℂ → ℂ} (hL : ContinuousAt L (w-A)) (σ : ℝ) :
    Tendsto (fun k => L (openedLipPhysicalNormal w v σ k-A))
      (𝓝[>] (0:ℝ)) (𝓝 (L (w-A))) :=
  hL.tendsto.comp (((continuous_id.sub continuous_const).tendsto w).comp
    (openedLipPhysicalNormal_tendsto w v σ))

theorem d8EndpointProfileH_collar_eventually_eq
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (tipUpper : Bool) {A w v : ℂ} {L : ℂ → ℂ} (σ : ℝ)
    {ρ c₁ C₁ : ℝ} (hd : 0 < C₁*ρ) (hL : ContinuousAt L (w-A))
    (hStrict : ‖L (w-A)‖ < C₁*ρ) :
    let H := d8EndpointUpperLevelH q p a b u h R lam d ε χ c A L
    let Z := openedLipPhysicalNormal w v σ
    (fun k => H (endpointTwoLipAngularRegion tipUpper (lensTurnAngleAtSq ρ c₁ C₁)) (Z k))
      =ᶠ[𝓝[>] (0:ℝ)]
    (fun k => H (endpointTwoLipAngularRegion tipUpper (fun _ => 2*Real.pi/3)) (Z k)) := by
  intro H Z
  have ht := endpointProfile_chart_normal_tendsto (v:=v) hL σ
  have hn := (continuous_norm.tendsto _).comp ht
  filter_upwards [hn.eventually (Iio_mem_nhds hStrict)] with k hk
  exact congrArg (fun g => d8ActualMellinLipRawRow q p a b u h R lam d ε χ c
    (upperVerticalGConstant a u h R lam ε) g (Z k))
    (endpointTwoLipAngularRegion_profile_collar (c₁:=c₁) hd tipUpper (mem_Iio.mp hk).le)

/-- True horizontal model anchoring supplies all three strict
guards at an interior parallel point. This is the same chart
identity, not a comparison with another parent's chart. -/
theorem endpointProfile_horizontal_point_strict_guards
    {ρ c₁ C₁ r : ℝ} (hρ : 0 < ρ) (hc : 0 < c₁) (hSmall : 2*c₁ ≤ C₁)
    (hr : 2*(C₁*ρ) < r) (upper : Bool) {z : ℂ}
    (hz : z=lensHorizontal (c₁*ρ) upper r) :
    2*(C₁*ρ) < ‖z‖ ∧ z.re < 0 ∧ z.im ≠ 0 := by
  have hm₀ : 0 < c₁*ρ := mul_pos hc hρ
  have hd : 0 < C₁*ρ := mul_pos (by linarith only [hc,hSmall]) hρ
  have hmD : c₁*ρ < C₁*ρ := mul_lt_mul_of_pos_right (by linarith only [hc,hSmall]) hρ
  have hm : c₁*ρ < r := hmD.trans (show C₁*ρ < r by linarith only [hd,hr])
  have hr₀ : 0 < r := hm₀.trans hm
  have hnorm : ‖z‖=r := by
    rw [hz,←lensBeta_polar_eq_horizontal _ _ upper hm₀.le hm]
    exact lensPoint_norm r upper _ hr₀.le
  refine ⟨hnorm.symm ▸ hr,?_,?_⟩
  · rw [hz,lensHorizontal_re]
    have hh := mul_pos (sub_pos.mpr hm) (add_pos hr₀ hm₀)
    have hs : 0 < r^2-(c₁*ρ)^2 := by nlinarith only [hh]
    exact neg_lt_zero.mpr (Real.sqrt_pos.2 hs)
  · rw [hz,lensHorizontal_im]
    cases upper <;> simp [lensHeight,hm₀.ne']

theorem d8EndpointProfileH_horizontal_eventually_eq
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (tipUpper : Bool) {A w v : ℂ} {L : ℂ → ℂ} (σ : ℝ)
    {ρ c₁ C₁ : ℝ} (hρ : 0 < ρ) (hc : 0 < c₁) (hSmall : 2*c₁ ≤ C₁)
    (hL : ContinuousAt L (w-A))
    (hStrict : 2*(C₁*ρ) < ‖L (w-A)‖)
    (hRe : (L (w-A)).re < 0) (hIm : (L (w-A)).im ≠ 0) :
    let H := d8EndpointUpperLevelH q p a b u h R lam d ε χ c A L
    let Z := openedLipPhysicalNormal w v σ
    (fun k => H (endpointTwoLipAngularRegion tipUpper (lensTurnAngleAtSq ρ c₁ C₁)) (Z k))
      =ᶠ[𝓝[>] (0:ℝ)]
    (fun k => H (endpointHorizontalStripRegion tipUpper (c₁*ρ)) (Z k)) := by
  intro H Z
  have ht := endpointProfile_chart_normal_tendsto (v:=v) hL σ
  have hn := (continuous_norm.tendsto _).comp ht
  have hx := (Complex.continuous_re.tendsto _).comp ht
  have hy := (Complex.continuous_im.tendsto _).comp ht
  have hY : ∀ᶠ k in 𝓝[>] (0:ℝ), (L (Z k-A)).im ≠ 0 := by
    rcases lt_or_gt_of_ne hIm with hy₁ | hy₂
    · exact (hy.eventually (Iio_mem_nhds hy₁)).mono (fun _ hz => (mem_Iio.mp hz).ne)
    · exact (hy.eventually (Ioi_mem_nhds hy₂)).mono (fun _ hz => (mem_Ioi.mp hz).ne')
  filter_upwards [hn.eventually (Ioi_mem_nhds hStrict),hx.eventually (Iio_mem_nhds hRe),hY]
    with k hk hx' hy'
  exact congrArg (fun g => d8ActualMellinLipRawRow q p a b u h R lam d ε χ c
    (upperVerticalGConstant a u h R lam ε) g (Z k))
    (endpointTwoLipAngularRegion_profile_horizontal hρ hc hSmall tipUpper
      (mem_Ioi.mp hk).le (mem_Iio.mp hx') hy')

/-- C's checked ordinary collar receipt, on its own arclength
point and velocity, transfers to the single-profile D8Row. -/
theorem CauchyLensEndpointCollar.d8EndpointProfileH_signed_normal
    {C : CauchyLensEndpointChart} {ρ : ℝ} (P : CauchyLensEndpointCollar C ρ)
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (A : ℂ) (L : ℂ → ℂ) (tipUpper right : Bool) (s : ℝ) {c₁ C₁ : ℝ}
    (hd : 0 < C₁*ρ) (hL : ContinuousAt L (P.point s-A))
    (hStrict : ‖L (P.point s-A)‖ < C₁*ρ)
    (hLocal : P.physicalExteriorHNormalJump q p a b u h R lam d ε χ c
      (upperVerticalGConstant a u h R lam ε) A L tipUpper right s) :
    let H := d8EndpointUpperLevelH q p a b u h R lam d ε χ c A L
      (endpointTwoLipAngularRegion tipUpper (lensTurnAngleAtSq ρ c₁ C₁))
    let w := P.point s
    let σ : ℝ := if tipUpper then -1 else 1
    let Z (τ : ℝ) := openedLipPhysicalNormal w (P.velocity s) (σ*τ)
    let raw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c
      (upperVerticalGConstant a u h R lam ε)
    Tendsto (fun k => H (Z 1 k)) (𝓝[>] (0:ℝ)) (𝓝 (raw (if right then some false else none) w)) ∧
    Tendsto (fun k => H (Z (-1) k)) (𝓝[>] (0:ℝ)) (𝓝 (raw (if right then none else some true) w)) := by
  intro H w σ Z raw
  obtain ⟨hPlus,hMinus,_⟩ := hLocal
  have hTo : Continuous (WithLp.toLp 2 : (Fin 2 → ℂ) → D8Row) :=
    PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)
  have hLiftPlus := (hTo.tendsto _).comp hPlus
  have hLiftMinus := (hTo.tendsto _).comp hMinus
  exact ⟨hLiftPlus.congr' (d8EndpointProfileH_collar_eventually_eq q p a b u h R lam d ε χ c
      tipUpper (v:=P.velocity s) (σ*1) (c₁:=c₁) hd hL hStrict).symm,
    hLiftMinus.congr' (d8EndpointProfileH_collar_eventually_eq q p a b u h R lam d ε χ c
      tipUpper (v:=P.velocity s) (σ*(-1)) (c₁:=c₁) hd hL hStrict).symm⟩

/-- Normal trace transfer on a true chart horizontal arm. The local
ordinary limit is an explicit input, on the very same signed normal;
there is no inference of that limit from a Cauchy L² operator or from
either endpoint angle condition. -/
theorem d8EndpointProfileH_horizontal_signed_normal_of_local
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (tipUpper : Bool) {A w v : ℂ} {L : ℂ → ℂ} (σ : ℝ)
    {ρ c₁ C₁ r : ℝ} (hρ : 0 < ρ) (hc : 0 < c₁) (hSmall : 2*c₁ ≤ C₁)
    (upper : Bool) (hr : 2*(C₁*ρ) < r) (hL : ContinuousAt L (w-A))
    (hChart : L (w-A)=lensHorizontal (c₁*ρ) upper r) (hBank : D8Row) :
    let H := d8EndpointUpperLevelH q p a b u h R lam d ε χ c A L
    let Z := openedLipPhysicalNormal w v σ
    Tendsto (fun k => H (endpointHorizontalStripRegion tipUpper (c₁*ρ)) (Z k))
      (𝓝[>] (0:ℝ)) (𝓝 hBank) →
    Tendsto (fun k => H (endpointTwoLipAngularRegion tipUpper (lensTurnAngleAtSq ρ c₁ C₁)) (Z k))
      (𝓝[>] (0:ℝ)) (𝓝 hBank) := by
  intro H Z hLocal
  obtain ⟨hStrict,hRe,hIm⟩ := endpointProfile_horizontal_point_strict_guards hρ hc hSmall hr upper hChart
  exact hLocal.congr' (d8EndpointProfileH_horizontal_eventually_eq q p a b u h R lam d ε χ c
    tipUpper (v:=v) σ hρ hc hSmall hL hStrict hRe hIm).symm

end Nuttall.DeficitI
