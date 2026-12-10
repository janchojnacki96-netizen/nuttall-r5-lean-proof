import Nuttall.DeficitIPhysicalChartQuantitativeInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Outward direction of the actual physical Airy chart

The positive axis of the upper chart is at angle +2θ/3 relative to
the upward vertical, and at the lower end the signs reverse. These
are consequences of the principal logarithms in B's chart and the
actual phase multiplier, not assumptions about a graph slope.
-/

noncomputable section

open Set Metric Complex MeasureTheory
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointMultiplier
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped Interval ComplexConjugate

namespace Nuttall.DeficitI

/-- Endpoint quadrant with strict signed imaginary component even if
the real coordinate a vanishes. The two integral contributions have
their signs separately; no limiting use of the positive-a result. -/
theorem phaseM_endpoint_quadrant
    {u h R ε σ : ℝ} {A : ℂ}
    (hu : 0 < u) (hh : 0 ≤ h) (hR : 0 < R) (he : 0 ≤ ε)
    (ha : 0 ≤ A.re) (hAim : 0 < σ*A.im) :
    0 ≤ (phaseM u h R ε A).re ∧
      (2/R)*((σ*A.im)/Complex.normSq A) ≤ -σ*(phaseM u h R ε A).im := by
  let D := phaseDenom u h A
  have him : A.im ≠ 0 := by
    intro heq
    rw [heq,mul_zero] at hAim
    linarith
  let d := min u |A.im| / 2
  have hd : 0 < d := div_pos (lt_min hu (abs_pos.mpr him)) (by norm_num)
  have hdu : 2*d ≤ u := by dsimp [d]; linarith [min_le_left u |A.im|]
  have hdb : 2*d ≤ |A.im| := by dsimp [d]; linarith [min_le_right u |A.im|]
  have hD₀ (s : ℝ) (hs : s ∈ Icc 0 1) : D s ≠ 0 := by
    intro H
    have H' := phaseDenom_endpoint_lower hu hh ha hdu hdb hs
    change d ≤ ‖D s‖ at H'
    rw [H,norm_zero] at H'
    linarith
  have hDre (s : ℝ) (hs : s ∈ Icc 0 1) : 0 ≤ (D s).re := by
    have H' : (D s).re = (1-s)*(u+h*s)+s*A.re := by simp [D,phaseDenom,Complex.mul_re]
    rw [H']
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hs.2) (add_nonneg hu.le (mul_nonneg hh hs.1)))
      (mul_nonneg hs.1 ha)
  have hDim (s : ℝ) : (D s).im = s*A.im := by simp [D,phaseDenom,Complex.mul_im]
  have hcont : ContinuousOn D (Icc 0 1) := by unfold D phaseDenom; fun_prop
  have hi : IntervalIntegrable (fun s => (D s)⁻¹) volume 0 1 :=
    (hcont.inv₀ hD₀).intervalIntegrable_of_Icc (by norm_num)
  let J := ∫ s in (0:ℝ)..1, (D s)⁻¹
  have hJre : J.re = ∫ s in (0:ℝ)..1, ((D s)⁻¹).re := by
    simpa only [J,Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  have hJim : J.im = ∫ s in (0:ℝ)..1, ((D s)⁻¹).im := by
    simpa only [J,Complex.imCLM_apply] using (Complex.imCLM.intervalIntegral_comp_comm hi).symm
  have hJr : 0 ≤ J.re := by
    rw [hJre]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro s hs
    rw [Complex.inv_re]
    exact div_nonneg (hDre s hs) (Complex.normSq_nonneg _)
  have hJi : 0 ≤ -σ*J.im := by
    rw [hJim, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro s hs
    rw [Complex.inv_im,hDim,← mul_div_assoc]
    exact div_nonneg (by nlinarith only [mul_nonneg hs.1 hAim.le]) (Complex.normSq_nonneg _)
  have hAi : -σ*A⁻¹.im = (σ*A.im)/Complex.normSq A := by
    rw [Complex.inv_im,← mul_div_assoc]
    ring
  have hAr : 0 ≤ A⁻¹.re := by
    rw [Complex.inv_re]
    exact div_nonneg ha (Complex.normSq_nonneg _)
  change 0 ≤ (((2/R:ℝ):ℂ)*A⁻¹+(ε:ℂ)*J).re ∧
    (2/R)*((σ*A.im)/Complex.normSq A) ≤ -σ*(((2/R:ℝ):ℂ)*A⁻¹+(ε:ℂ)*J).im
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  refine ⟨add_nonneg (mul_nonneg (by positivity) hAr) (mul_nonneg he hJr), ?_⟩
  rw [← hAi]
  have h := mul_nonneg he hJi
  nlinarith only [h]

private theorem physicalArg_signed_bounds {M : ℂ} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hM : 0 ≤ M.re) (hMi : 0 < -σ*M.im) :
    let θ := -σ*Complex.arg M
    0 < θ ∧ θ ≤ Real.pi/2 ∧ Complex.arg M = -σ*θ := by
  intro θ
  have hargs : -(Real.pi/2) ≤ Complex.arg M ∧ Complex.arg M ≤ Real.pi/2 := by
    rw [Complex.arg_of_re_nonneg hM]
    exact ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have hconv : Complex.arg M = -σ*θ := by
    rcases hσ with hs | hs <;> simp [θ,hs]
  refine ⟨?_,?_,hconv⟩
  · rcases hσ with hs | hs
    · have hneg : M.im < 0 := by rw [hs] at hMi; linarith
      have h := Complex.arg_neg_iff.mpr hneg
      simp only [θ,hs,neg_one_mul]
      linarith
    · have hpos : 0 < M.im := by rw [hs] at hMi; linarith
      have hx : 0 < Complex.arg M := by
        rw [Complex.arg_of_re_nonneg hM]
        exact Real.arcsin_pos.mpr (div_pos hpos (by
          apply norm_pos_iff.mpr
          intro H
          rw [H,Complex.zero_im] at hpos
          linarith))
      simpa [θ,hs] using hx
  · rcases hσ with hs | hs
    · simp only [θ,hs,neg_one_mul]; linarith [hargs.1]
    · simpa [θ,hs] using hargs.2

private theorem physicalArg_endpointFactor {b σ : ℝ} (hb : 0 < b)
    (hσ : σ = 1 ∨ σ = -1) :
    let B₀ := endpointFactor b σ
    B₀ ≠ 0 ∧ Complex.arg B₀ = σ*(Real.pi/4) := by
  intro B₀
  let o := (σ:ℂ)*I
  have hBr : 0 < B₀.re := Real.sqrt_pos_of_pos hb
  have hBne : B₀ ≠ 0 := by intro H; rw [H,Complex.zero_re] at hBr; linarith
  have ho : Complex.arg o = σ*(Real.pi/2) := by
    rcases hσ with hs | hs <;> simp [o,hs,Complex.arg_I,Complex.arg_neg_I]
  have hBs : B₀*B₀ = ((2*b:ℝ):ℂ)*o := by
    rcases hσ with hs | hs <;>
      apply Complex.ext <;> simp [B₀,endpointFactor,o,hs,Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [Real.sq_sqrt hb.le]
  have habs : |Complex.arg B₀| < Real.pi/2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hBr)
  have H := Complex.arg_mul hBne hBne (show Complex.arg B₀+Complex.arg B₀ ∈ Ioc (-Real.pi) Real.pi from
    ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩)
  rw [hBs, Complex.arg_real_mul o (by positivity), ho] at H
  exact ⟨hBne, by linarith⟩

private theorem physicalAxis_of_q_arg {Q : ℂ} {σ θ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ Real.pi/2)
    (hargQ : Complex.arg Q = σ*(Real.pi/4-θ)) :
    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let V := (Complex.exp ((Complex.log Q-κ)/3)^2)⁻¹
    let o := (σ:ℂ)*I
    let δ := σ*(2*θ/3)
    V ≠ 0 ∧ |δ| ≤ Real.pi/3 ∧
    V = (‖V‖:ℂ)*(o*Complex.exp ((δ:ℂ)*I)) ∧
    ‖V‖/2 ≤ ((starRingEnd ℂ) o*V).re := by
  intro κ V o δ
  let w := (2/3:ℂ)*(κ-Complex.log Q)
  have he : V = Complex.exp w := by
    unfold V w
    rw [← Complex.exp_nat_mul _ 2, ← Complex.exp_neg]
    congr 1
    ring
  have hwim : w.im = σ*(Real.pi/2)+δ := by
    unfold w κ δ
    rw [show (2/3:ℂ) = ((2/3:ℝ):ℂ) by push_cast; rfl]
    simp [Complex.mul_im, Complex.sub_im, Complex.mul_re, Complex.log_im, hargQ]
    ring
  have hw : w = (w.re:ℂ)+((σ*(Real.pi/2)+δ:ℝ):ℂ)*I := by
    apply Complex.ext
    · simp [Complex.mul_re]
    · simpa [Complex.mul_im] using hwim
  have ho : Complex.exp (((σ*(Real.pi/2):ℝ):ℂ)*I) = o := by
    rcases hσ with hs | hs
    · simp [o,hs]
    · rw [hs,show (((-1:ℝ)*(Real.pi/2):ℝ):ℂ)*I = -(Real.pi:ℂ)/2*I by push_cast; ring,
          Complex.exp_neg_pi_div_two_mul_I]
      simp [o,hs]
  have hoNorm : ‖o‖ = 1 := by
    rcases hσ with hs | hs <;> simp [o,hs,neg_mul]
  have hpolar : V = (‖V‖:ℂ)*(o*Complex.exp ((δ:ℂ)*I)) := by
    have H : (‖V‖:ℂ) = Complex.exp (w.re:ℂ) := by
      rw [he,Complex.norm_exp,Complex.ofReal_exp]
    calc
      V = Complex.exp w := he
      _ = Complex.exp (w.re:ℂ)*(o*Complex.exp ((δ:ℂ)*I)) := by
        conv_lhs => rw [hw]
        rw [Complex.exp_add,Complex.ofReal_add,add_mul,Complex.exp_add,ho]
      _ = _ := by rw [H]
  have hδ : |δ| ≤ Real.pi/3 := by
    have hσabs : |σ| = 1 := by rcases hσ with hs | hs <;> simp [hs]
    rw [show |δ| = |σ| * |2*θ/3| from abs_mul _ _, hσabs, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2*θ/3)]
    linarith
  refine ⟨he.symm ▸ Complex.exp_ne_zero w, hδ, hpolar, ?_⟩
  have hcos : 1/2 ≤ Real.cos δ := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs δ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) hδ
  have hproj : ((starRingEnd ℂ) o*V).re = ‖V‖*Real.cos δ := by
    calc
      _ = ((‖V‖:ℂ)*((starRingEnd ℂ) o*o)*Complex.exp ((δ:ℂ)*I)).re := by
        conv_lhs => rw [hpolar]
        congr 1
        ring
      _ = _ := by
        simp only [Complex.conj_mul',hoNorm,Complex.ofReal_one,one_pow,mul_one,
          Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
          Complex.exp_ofReal_mul_I_re]
  rw [hproj]
  linarith only [mul_le_mul_of_nonneg_left hcos (norm_nonneg V)]

/-- True center direction from the same principal branch as the
physical Cauchy and Airy charts. The lower-end formula uses σ = −1
and the actual outward direction −I, not an orientation borrowed
from the upper end. The right-hand projection is length-scaled;
the displayed polar identity is directly usable by the D8 circle
partition with its own normalization to a unit tangent. -/
theorem physicalEndpointChart_outward_axis
    {a b u h R ε σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hh : 0 ≤ h)
    (hR : 0 < R) (he : 0 ≤ ε) (hσ : σ = 1 ∨ σ = -1) :
    let A := endpointPoint a b σ
    let B₀ := endpointFactor b σ
    let M := phaseM u h R ε A
    let H := endpointH (2*(A-(a:ℂ))) B₀ (fun ξ => phaseM u h R ε (A+ξ))
    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let L := chartL H κ
    let V := (deriv L 0)⁻¹
    let o := (σ:ℂ)*I
    let θ := -σ*Complex.arg M
    let δ := σ*(2*θ/3)
    0 < θ ∧ θ ≤ Real.pi/2 ∧ V ≠ 0 ∧ |δ| ≤ Real.pi/3 ∧
    V = (‖V‖:ℂ)*(o*Complex.exp ((δ:ℂ)*I)) ∧
    ‖V‖/2 ≤ ((starRingEnd ℂ) o*V).re := by
  intro A B₀ M H κ L V o θ δ
  have hAim : σ*A.im = b := by
    rcases hσ with hs | hs <;> simp [A,endpointPoint,hs]
  have hAir : 0 < σ*A.im := by rwa [hAim]
  have hAabs : 0 < |A.im| := by
    rcases hσ with hs | hs <;> simp [A,endpointPoint,hs,abs_of_pos hb,hb]
  have hAne : A ≠ 0 := by
    intro heq
    rw [heq,Complex.zero_im,mul_zero] at hAir
    linarith
  obtain ⟨hMr,hMi⟩ := phaseM_endpoint_quadrant hu hh hR he
    (show 0 ≤ A.re from ha) hAir
  have hIm : 0 < -σ*M.im :=
    (mul_pos (by positivity : 0 < 2/R) (div_pos hAir (Complex.normSq_pos.mpr hAne))).trans_le hMi
  have hMne : M ≠ 0 := by
    intro heq
    rw [heq,Complex.zero_im,mul_zero] at hIm
    linarith
  obtain ⟨hθ₀,hθ,hMArg⟩ := physicalArg_signed_bounds hσ hMr hIm
  obtain ⟨hBne,hBArg⟩ := physicalArg_endpointFactor hb hσ
  have hHval : H 0 = B₀*M := by simp [H, M, endpointH, rootFactor_zero]
  have hHpos : 0 < (H 0).re := by
    rw [hHval]
    exact endpoint_B0_phaseM_re_pos ha hb hu hh hR he hσ
  have hHa : AnalyticAt ℂ H 0 :=
    endpointH_analytic (phaseM_analytic_at_endpoint hu hh ha hAabs)
  obtain ⟨_,_,hd,_⟩ := endpoint_chart_local κ hHa hHpos
  have hArgSum : Complex.arg B₀ + Complex.arg M ∈ Ioc (-Real.pi) Real.pi := by
    rw [hBArg,hMArg]
    change σ*(Real.pi/4)+(-σ)*θ ∈ Ioc (-Real.pi) Real.pi
    have hLo : 0 < θ := hθ₀
    have hHi : θ ≤ Real.pi/2 := hθ
    rcases hσ with hs | hs <;> rw [hs] <;> exact
      ⟨by linarith only [Real.pi_pos,hLo,hHi], by linarith only [Real.pi_pos,hLo,hHi]⟩
  have hQarg : Complex.arg (chartQ H 0) = σ*(Real.pi/4-θ) := by
    rw [chartQ_zero,hHval,div_eq_mul_inv,
      show (2:ℂ)⁻¹ = ((1/2:ℝ):ℂ) by push_cast; ring,
      Complex.arg_mul_real (by norm_num) (B₀*M), Complex.arg_mul hBne hMne hArgSum,hBArg,hMArg]
    ring
  have hV : V = (Complex.exp ((Complex.log (chartQ H 0)-κ)/3)^2)⁻¹ := by
    unfold V L
    rw [hd.deriv]
    rfl
  refine ⟨hθ₀,hθ,?_⟩
  rw [hV]
  exact physicalAxis_of_q_arg hσ hθ₀.le hθ hQarg

/-- Apply the exact physical relative-angle formula to the quantitatively
constructed inverse, retaining the already proved positive lower speed.
With δ = σ 2θ/3 this supplies the circle-partition direction input as a
complex exponential (or equivalently the unit-circle map). -/
theorem physicalEndpointInverseCertificate_outward
    {a b u h R ε σ r s dlo dhi K : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hh : 0 ≤ h)
    (hR : 0 < R) (he : 0 ≤ ε) (hσ : σ = 1 ∨ σ = -1) :
    let A := endpointPoint a b σ
    let B₀ := endpointFactor b σ
    let M := phaseM u h R ε A
    let H := endpointH (2*(A-(a:ℂ))) B₀ (fun ξ => phaseM u h R ε (A+ξ))
    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let L := chartL H κ
    let o := (σ:ℂ)*I
    let θ := -σ*Complex.arg M
    let δ := σ*(2*θ/3)
    ∀ D : PhysicalEndpointInverseCertificate A L r s dlo dhi K,
      0 < θ ∧ θ ≤ Real.pi/2 ∧ D.Z₁ 0 ≠ 0 ∧ dhi⁻¹ ≤ ‖D.Z₁ 0‖ ∧ |δ| ≤ Real.pi/3 ∧
      D.Z₁ 0 = (‖D.Z₁ 0‖:ℂ)*(o*Complex.exp ((δ:ℂ)*I)) ∧
      ‖D.Z₁ 0‖/2 ≤ ((starRingEnd ℂ) o*D.Z₁ 0).re := by
  intro A B₀ M H κ L o θ δ D
  obtain ⟨hθ₀,hθ,hV,hδ,hpolar,hproj⟩ := physicalEndpointChart_outward_axis ha hb hu hh hR he hσ
  exact ⟨hθ₀,hθ,D.centerDerivative ▸ hV,D.centerSpeedLower,hδ,
    D.centerDerivative ▸ hpolar,D.centerDerivative ▸ hproj⟩

/-- The same explicit multiplier bound for both endpoints. -/
def endpointAxisMultiplierUpper (C E : ℝ) : ℝ :=
  let d := min (endpointUMin C) (endpointBMin C E) / 2
  (2/endpointRMin C+E)/(d/2)

/-- Positive uniform horizontal component of the unit negative ray. -/
def endpointNegativeRayHorizontalMargin (C E : ℝ) : ℝ :=
  (2/3)*(2*endpointBMin C E/((endpointRMax C)^3*endpointAxisMultiplierUpper C E))

theorem endpointNegativeRayHorizontalMargin_pos {C E : ℝ} (hE : 0 ≤ E) :
    0 < endpointNegativeRayHorizontalMargin C E := by
  have hU := endpointUMin_pos C
  have hb := endpointBMin_pos (C := C) hE
  have hR₀ := endpointRMin_pos C
  have hR := endpointRMax_pos C
  have hd : 0 < min (endpointUMin C) (endpointBMin C E)/2 :=
    div_pos (lt_min hU hb) (by norm_num)
  unfold endpointNegativeRayHorizontalMargin endpointAxisMultiplierUpper
  positivity

private theorem physicalAxis_negative_re
    {V : ℂ} {σ θ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hv : V = (‖V‖:ℂ)*(((σ:ℂ)*I)*Complex.exp (((σ*(2*θ/3):ℝ):ℂ)*I))) :
    (-V).re = ‖V‖*Real.sin (2*θ/3) := by
  conv_lhs => rw [hv]
  simp only [Complex.neg_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,zero_sub,add_zero,sub_zero,
    Complex.exp_ofReal_mul_I_im]
  rcases hσ with hs | hs
  · rw [hs,one_mul,one_mul]
    ring
  · simp [hs,Real.sin_neg]

/-- Under the actual saddle equations the inward negative-ray tangent
has a q-independent *strict* horizontal component. Concavity of sine
gives the dimensionless margin, which can also be multiplied by the
known lower chart speed to bound the actual horizontal derivative. -/
theorem physicalEndpointInverseCertificate_inward_uniform
    {C E a b u h R lam ε σ r s dlo dhi K : ℝ} (hE : 0 ≤ E)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u) (hR : 0 < R)
    (he : 0 ≤ ε) (heE : ε ≤ E) (hl : (1/2:ℝ) ≤ lam) (hL : lam ≤ 4/3)
    (hσ : σ = 1 ∨ σ = -1)
    (hs : h = lam * R / (2 + ε * R))
    (hsum : u = R - h) (hab : a = u - h) (hb₂ : b^2 = 4*u*h)
    (hsolve : 2/R = 1 + ε*(Real.log u + 1-C)) :
    let A := endpointPoint a b σ
    let B₀ := endpointFactor b σ
    let M := phaseM u h R ε A
    let H := endpointH (2*(A-(a:ℂ))) B₀ (fun ξ => phaseM u h R ε (A+ξ))
    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let L := chartL H κ
    let o := (σ:ℂ)*I
    let θ := -σ*Complex.arg M
    let μ := endpointNegativeRayHorizontalMargin C E
    ∀ D : PhysicalEndpointInverseCertificate A L r s dlo dhi K,
      0 < μ ∧ μ ≤ Real.sin (2*θ/3) ∧
      μ*‖D.Z₁ 0‖ ≤ (-D.Z₁ 0).re ∧
      μ*dhi⁻¹ ≤ (-D.Z₁ 0).re ∧
      ‖D.Z₁ 0‖/2 ≤ ((starRingEnd ℂ) (-o)*(-D.Z₁ 0)).re := by
  intro A B₀ M H κ L o θ μ D
  obtain ⟨hRlo,hRhi,huLo,_,hhLo,_,hbLo,_⟩ :=
    endpointSaddle_box hR hu hb he heE hl hL hs hsum hb₂ hsolve
  let U := endpointRMax C
  let b₀ := endpointBMin C E
  let d := min (endpointUMin C) b₀ / 2
  let J := endpointAxisMultiplierUpper C E
  have hb₀ : 0 < b₀ := endpointBMin_pos hE
  have hb' : 0 < b := hb₀.trans_le hbLo
  have hh : 0 ≤ h := (endpointHMin_pos hE).le.trans hhLo
  have hd : 0 < d := div_pos (lt_min (endpointUMin_pos C) hb₀) (by norm_num)
  have hRlo₀ := endpointRMin_pos C
  have hU : 0 < U := endpointRMax_pos C
  have hdu : 2*d ≤ u := by dsimp [d]; linarith [(min_le_left (endpointUMin C) b₀).trans huLo]
  have hAabs : |A.im| = b := by
    rcases hσ with hsign | hsign <;> simp [A,endpointPoint,hsign,abs_of_nonneg hb]
  have hdb : 2*d ≤ |A.im| := by
    rw [hAabs]
    dsimp [d]
    linarith [(min_le_right (endpointUMin C) b₀).trans hbLo]
  have hJ : 0 < J := by unfold J endpointAxisMultiplierUpper; positivity
  obtain ⟨_,hJb⟩ := endpointPhaseMultiplier_uniformDisk hu hh hR he hd
    (show 0 ≤ A.re from ha) hdu hdb
  have hMbound : ‖M‖ ≤ J := by
    have H' := hJb 0 (mem_ball_self (by positivity : 0 < d/2))
    rw [add_zero] at H'
    exact H'.trans (div_le_div_of_nonneg_right
      (add_le_add (div_le_div_of_nonneg_left (by norm_num) hRlo₀ hRlo) heE) (by positivity))
  have hAim : σ*A.im = b := by
    rcases hσ with hs | hs <;> simp [A,endpointPoint,hs]
  have hAim₀ : 0 < σ*A.im := by rwa [hAim]
  have hN : Complex.normSq A = R^2 := by
    rw [Complex.normSq_apply]
    have hgeom : a^2+b^2 = R^2 := by
      rw [hab,hb₂,show R=u+h by linarith]
      ring
    rcases hσ with hsign | hsign <;>
      simp [A,endpointPoint,hsign] <;> nlinarith only [hgeom]
  have hMi := (phaseM_endpoint_quadrant hu hh hR he
    (show 0 ≤ A.re from ha) hAim₀).2
  rw [hAim,hN,show (2/R)*(b/R^2) = 2*b/R^3 by field_simp [hR.ne'] ] at hMi
  have hlower : 2*b₀/U^3 ≤ -σ*M.im := by
    refine le_trans ?_ hMi
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hbLo (by norm_num)) (by positivity)
      (pow_le_pow_left₀ hR.le hRhi 3)
  have hIm : 0 < -σ*M.im := (by positivity : 0 < 2*b₀/U^3).trans_le hlower
  have hMpos : 0 < ‖M‖ := by
    apply norm_pos_iff.mpr
    intro heq
    rw [heq,Complex.zero_im,mul_zero] at hIm
    linarith
  have hsin : Real.sin θ = (-σ*M.im)/‖M‖ := by
    rcases hσ with hsign | hsign <;> simp [θ,hsign,Real.sin_neg,Complex.sin_arg,neg_div]
  have hsinlow : 2*b₀/(U^3*J) ≤ Real.sin θ := by
    rw [hsin,← div_div]
    exact div_le_div₀ hIm.le hlower hMpos hMbound
  obtain ⟨hθ₀,hθ,_ ,hSpeed,_,hpolar,hproj⟩ :=
    physicalEndpointInverseCertificate_outward ha hb' hu hh hR he hσ D
  have hconc : (2/3)*Real.sin θ ≤ Real.sin (2*θ/3) := by
    have hC := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show θ ∈ Icc 0 Real.pi from ⟨hθ₀.le,by linarith only [hθ,Real.pi_pos]⟩)
      (show (0:ℝ) ≤ 1/3 by norm_num) (show (0:ℝ) ≤ 2/3 by norm_num)
      (show (1/3:ℝ)+2/3 = 1 by norm_num)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.sin_zero] at hC
    convert hC using 1
    congr 1
    ring
  have hMargin : μ ≤ Real.sin (2*θ/3) :=
    (mul_le_mul_of_nonneg_left hsinlow (by norm_num : (0:ℝ) ≤ 2/3)).trans hconc
  have hμ : 0 < μ := endpointNegativeRayHorizontalMargin_pos hE
  have hx := physicalAxis_negative_re (V := D.Z₁ 0) hσ hpolar
  have hrel : μ*‖D.Z₁ 0‖ ≤ (-D.Z₁ 0).re := by
    rw [hx,mul_comm μ]
    exact mul_le_mul_of_nonneg_left hMargin (norm_nonneg _)
  have hy : ‖D.Z₁ 0‖/2 ≤ ((starRingEnd ℂ) (-o)*(-D.Z₁ 0)).re := by
    simpa only [map_neg,neg_mul_neg] using hproj
  exact ⟨hμ,hMargin,hrel,(mul_le_mul_of_nonneg_left hSpeed hμ.le).trans hrel,hy⟩

end Nuttall.DeficitI
