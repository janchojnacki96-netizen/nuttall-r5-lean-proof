import Nuttall.DeficitICurvedRoot
import Nuttall.DeficitISlitDeformation

namespace Nuttall.DeficitI.SlitCauchyBounds

open Complex Set Filter MeasureTheory Metric
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.SlitDeformation
open scoped Interval Topology

noncomputable section

def circleDensity
    (a b : ℝ) (χ : ℝ → ℝ)
    (w C : ℂ) (δ θ : ℝ) : ℂ :=
  deriv (circleMap C δ) θ /
    (curvedRoot a b χ (circleMap C δ θ) *
      (circleMap C δ θ-w))

def upperCap
    (a b : ℝ) (χ : ℝ → ℝ)
    (w : ℂ) (δ : ℝ) : ℂ :=
  ∫ θ in Real.pi..0,
    circleDensity a b χ w
      (cartPoint a b) δ θ

def lowerCap
    (a b : ℝ) (χ : ℝ → ℝ)
    (w : ℂ) (δ : ℝ) : ℂ :=
  ∫ θ in (0:ℝ)..(-Real.pi),
    circleDensity a b χ w
      (cartPoint a (-b)) δ θ

def outerCircle
    (a b : ℝ) (χ : ℝ → ℝ)
    (w : ℂ) (R : ℝ) : ℂ :=
  ∫ θ in (0:ℝ)..(2*Real.pi),
    circleDensity a b χ w 0 R θ

/-- Both banks are initially integrated upwards.
The right bank is subtracted in the boundary. -/
def bankUp
    (a b : ℝ) (χ χ' : ℝ → ℝ)
    (w : ℂ) (δ : ℝ) : ℂ :=
  ∫ y in (-b)..b,
    ((χ' y:ℂ)+Complex.I) /
      (curvedRoot a b χ
        (cartPoint (χ y+δ) y) *
          (cartPoint (χ y+δ) y-w))

private theorem off_cut_endpoints
    {a b : ℝ} {χ : ℝ → ℝ} {z : ℂ}
    (hb : 0 < b)
    (hL : χ (-b) = a)
    (hR : χ b = a)
    (hz : z ∉ curvedCut b χ) :
    z ≠ cartPoint a b ∧
      z ≠ cartPoint a (-b) := by

  have hA : cartPoint a b ∈ curvedCut b χ := by
    simp [curvedCut,hR,
      show -b ≤ b by linarith]

  have hB : cartPoint a (-b) ∈ curvedCut b χ := by
    simp [curvedCut,hL,
      show -b ≤ b by linarith]

  constructor
  · intro E
    exact hz (E.symm ▸ hA)
  · intro E
    exact hz (E.symm ▸ hB)

private theorem root_on_circle_cont
    {a b δ α β : ℝ}
    {χ : ℝ → ℝ} {C : ℂ}
    (hb : 0 < b)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a)
    (hR : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hpath : ∀ θ ∈ Icc α β,
      circleMap C δ θ ∉ curvedCut b χ) :
    ContinuousOn
      (fun θ =>
        curvedRoot a b χ (circleMap C δ θ))
      (Icc α β) := by

  have hhol :=
    curvedRoot_holomorphic
      hb hc hL hR hχ

  intro θ hθ

  exact ((hhol _
    (hpath θ hθ)).continuousAt.comp
      (continuous_circleMap C δ).continuousAt).continuousWithinAt

/-! Exact geometry of the two outer semicircles. -/

private theorem circle_im
    (C : ℂ) (δ θ : ℝ) :
    (circleMap C δ θ).im =
      C.im+δ*Real.sin θ := by

  have H := congrArg Complex.im
    (circleMap_sub_center C δ θ)

  rw [Complex.sub_im,circleMap_zero_im] at H
  linarith

theorem upper_cap_off_cut
    {a b δ θ : ℝ} {χ : ℝ → ℝ}
    (hδ : 0 < δ)
    (hR : χ b = a)
    (ht : θ ∈ Icc 0 Real.pi) :
    circleMap (cartPoint a b) δ θ
      ∉ curvedCut b χ := by

  let z := circleMap (cartPoint a b) δ θ

  have hi : b ≤ z.im := by
    dsimp [z]
    rw [circle_im,cartPoint_im]
    exact le_add_of_nonneg_right
      (mul_nonneg hδ.le
        (Real.sin_nonneg_of_mem_Icc ht))

  intro hz

  have hy : z.im = b :=
    le_antisymm hz.1.2 hi

  have hx := hz.2
  rw [hy,hR] at hx

  have he : z = cartPoint a b := by
    apply Complex.ext
    · simpa only [cartPoint_re] using hx
    · simpa only [cartPoint_im] using hy

  exact (circleMap_ne_center hδ.ne') he

theorem lower_cap_off_cut
    {a b δ θ : ℝ} {χ : ℝ → ℝ}
    (hδ : 0 < δ)
    (hL : χ (-b) = a)
    (ht : θ ∈ Icc (-Real.pi) 0) :
    circleMap (cartPoint a (-b)) δ θ
      ∉ curvedCut b χ := by

  let z := circleMap (cartPoint a (-b)) δ θ

  have hi : z.im ≤ -b := by
    dsimp [z]
    rw [circle_im,cartPoint_im]
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hδ.le
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le
          ht.2 ht.1))

  intro hz

  have hy : z.im = -b :=
    le_antisymm hi hz.1.1

  have hx := hz.2
  rw [hy,hL] at hx

  have he : z = cartPoint a (-b) := by
    apply Complex.ext
    · simpa only [cartPoint_re] using hx
    · simpa only [cartPoint_im] using hy

  exact (circleMap_ne_center hδ.ne') he

/-! Small arcs: instantiate the existing bound
with the actual curved root. -/

theorem curved_endpoint_arc_bound
    {a b D δ α β : ℝ}
    {χ : ℝ → ℝ} {w C E : ℂ}
    (hb : 0 < b)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a)
    (hR : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hD : 0 < D)
    (hδ : 0 < δ)
    (hδb : δ ≤ b)
    (hδD : δ ≤ D)
    (hpair :
      (C = cartPoint a b ∧
        E = cartPoint a (-b)) ∨
      (C = cartPoint a (-b) ∧
        E = cartPoint a b))
    (hsep : 2*D ≤ ‖C-w‖)
    (hab : α ≤ β)
    (hpath : ∀ θ ∈ Icc α β,
      circleMap C δ θ ∉ curvedCut b χ) :

    IntervalIntegrable
      (circleDensity a b χ w C δ)
      volume α β ∧

    ‖∫ θ in α..β,
      circleDensity a b χ w C δ θ‖ ≤
      (Real.sqrt δ/(Real.sqrt b*D))*(β-α) := by

  let τ := fun θ =>
    curvedRoot a b χ (circleMap C δ θ)

  have hτc : ContinuousOn τ (Icc α β) :=
    root_on_circle_cont
      hb hc hL hR hχ hpath

  have hCE : 2*b ≤ ‖C-E‖ := by
    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (endpoints_distance a b hb).ge
    · rw [norm_sub_rev,endpoints_distance a b hb]

  have hsq : ∀ θ ∈ Icc α β,
      τ θ ^ 2 =
        (circleMap C δ θ-C)*
        (circleMap C δ θ-E) := by

    intro θ hθ

    obtain ⟨hA,hB⟩ :=
      off_cut_endpoints
        hb hL hR (hpath θ hθ)

    have H :=
      curvedRoot_square (χ := χ) hA hB

    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact H
    · exact H.trans (mul_comm _ _)

  exact endpoint_connector_bound
    (τ := τ)
    hb hD hδ hδb hδD
    hCE hsep hab hτc hsq

/-- Both clockwise caps, with their actual
decreasing angular orientation. -/
theorem oriented_caps_bound
    {a b D δ : ℝ}
    {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a)
    (hR : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hD : 0 < D)
    (hδ : 0 < δ)
    (hδb : δ ≤ b)
    (hδD : δ ≤ D)
    (hAw : 2*D ≤ ‖cartPoint a b-w‖)
    (hBw : 2*D ≤ ‖cartPoint a (-b)-w‖) :

    ‖upperCap a b χ w δ‖ ≤
      (Real.sqrt δ/(Real.sqrt b*D))*Real.pi ∧

    ‖lowerCap a b χ w δ‖ ≤
      (Real.sqrt δ/(Real.sqrt b*D))*Real.pi := by

  have HU :=
    curved_endpoint_arc_bound
      (C := cartPoint a b)
      (E := cartPoint a (-b))
      hb hc hL hR hχ hD hδ hδb hδD
      (Or.inl ⟨rfl,rfl⟩)
      hAw Real.pi_pos.le
      (fun θ hθ =>
        upper_cap_off_cut hδ hR hθ)

  have HD :=
    curved_endpoint_arc_bound
      (C := cartPoint a (-b))
      (E := cartPoint a b)
      hb hc hL hR hχ hD hδ hδb hδD
      (Or.inr ⟨rfl,rfl⟩)
      hBw (by linarith [Real.pi_pos])
      (fun θ hθ =>
        lower_cap_off_cut hδ hL hθ)

  constructor

  · unfold upperCap
    rw [intervalIntegral.integral_symm,norm_neg]
    simpa only [sub_zero] using HU.2

  · unfold lowerCap
    rw [intervalIntegral.integral_symm,norm_neg]
    simpa only [sub_neg_eq_add,zero_add]
      using HD.2

/-! Large circle: exact modulus of the existing
curved root gives the 1/R estimate. -/

private theorem large_separation
    {R : ℝ} {z v : ℂ}
    (hz : ‖z‖ = R)
    (hv : ‖v‖ ≤ R/2) :
    R/2 ≤ ‖z-v‖ := by

  have H := norm_add_le (z-v) v
  rw [sub_add_cancel,hz] at H
  linarith

theorem outerCircle_bound
    {a b R : ℝ}
    {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a)
    (hR : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hRpos : 0 < R)
    (hcut : ∀ z ∈ curvedCut b χ,
      ‖z‖ ≤ R/2)
    (hw : ‖w‖ ≤ R/2) :

    IntervalIntegrable
      (circleDensity a b χ w 0 R)
      volume 0 (2*Real.pi) ∧

    ‖outerCircle a b χ w R‖ ≤
      8*Real.pi/R := by

  have hAcut :
      cartPoint a b ∈ curvedCut b χ := by
    simp [curvedCut,hR,
      show -b ≤ b by linarith]

  have hBcut :
      cartPoint a (-b) ∈ curvedCut b χ := by
    simp [curvedCut,hL,
      show -b ≤ b by linarith]

  have hn (θ : ℝ) :
      ‖circleMap 0 R θ‖ = R := by
    rw [norm_circleMap_zero,
      abs_of_nonneg hRpos.le]

  have hoff (θ : ℝ) :
      circleMap 0 R θ ∉ curvedCut b χ := by
    intro H
    have H' := hcut _ H
    rw [hn] at H'
    linarith

  have hden (θ : ℝ) :
      (R/2)^2 ≤
        ‖curvedRoot a b χ (circleMap 0 R θ) *
          (circleMap 0 R θ-w)‖ := by

    let z := circleMap 0 R θ

    have hz : ‖z‖ = R := hn θ

    obtain ⟨hA,hB⟩ :=
      off_cut_endpoints hb hL hR (hoff θ)

    have hAs := large_separation
      hz (hcut _ hAcut)

    have hBs := large_separation
      hz (hcut _ hBcut)

    have hws := large_separation hz hw

    have hsq :
        (R/2)^2 ≤ ‖curvedRoot a b χ z‖^2 := by
      rw [curvedRoot_norm_sq hA hB,pow_two]
      exact mul_le_mul hAs hBs
        (by positivity) (norm_nonneg _)

    have hroot :
        R/2 ≤ ‖curvedRoot a b χ z‖ := by

      simpa only [
        Real.sqrt_sq
          (show 0 ≤ R/2 by positivity),
        Real.sqrt_sq (norm_nonneg _)]
        using Real.sqrt_le_sqrt hsq

    change (R/2)^2 ≤
      ‖curvedRoot a b χ z*(z-w)‖

    rw [norm_mul,pow_two]

    exact mul_le_mul hroot hws
      (by positivity) (norm_nonneg _)

  have hden0 (θ : ℝ) :
      curvedRoot a b χ (circleMap 0 R θ) *
        (circleMap 0 R θ-w) ≠ 0 := by
    intro H
    have H' := hden θ
    rw [H,norm_zero] at H'
    nlinarith [sq_pos_of_pos hRpos]

  have hτc :=
    root_on_circle_cont
      (C := 0) (δ := R)
      (α := 0) (β := 2*Real.pi)
      hb hc hL hR hχ
      (fun θ _ => hoff θ)

  have hcont : ContinuousOn
      (circleDensity a b χ w 0 R)
      (Icc 0 (2*Real.pi)) := by

    have hnum : Continuous
        (fun θ =>
          circleMap 0 R θ*Complex.I) :=
      (continuous_circleMap 0 R).mul
        continuous_const

    have hdc : ContinuousOn
        (fun θ =>
          curvedRoot a b χ (circleMap 0 R θ) *
            (circleMap 0 R θ-w))
        (Icc 0 (2*Real.pi)) :=
      hτc.mul
        ((continuous_circleMap 0 R).continuousOn.sub
          continuousOn_const)

    unfold circleDensity
    simp_rw [deriv_circleMap]

    exact hnum.continuousOn.div₀ hdc
      (fun θ _ => hden0 θ)

  have hbound (θ : ℝ) :
      ‖circleDensity a b χ w 0 R θ‖ ≤ 4/R := by

    unfold circleDensity

    rw [norm_div,deriv_circleMap,norm_mul,
      norm_circleMap_zero,
      abs_of_nonneg hRpos.le,
      Complex.norm_I,mul_one]

    calc
      _ ≤ R/(R/2)^2 :=
        div_le_div_of_nonneg_left
          hRpos.le (by positivity) (hden θ)
      _ = 4/R := by
        field_simp [hRpos.ne'] <;> ring

  refine ⟨
    hcont.intervalIntegrable_of_Icc
      (by positivity),?_⟩

  unfold outerCircle

  calc
    _ ≤ (4/R)*|2*Real.pi-0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun θ _ => hbound θ)
    _ = 8*Real.pi/R := by
      rw [sub_zero,abs_of_nonneg (by positivity)]
      ring

/-! Finite oriented residue identity:
the remaining geometric input is explicit. -/

/-- The endpoint and exterior error bounds,
together with the two bank limits and the
finite contour residue identity, imply
the scalar Cauchy identity with the correct
factor 1/2. -/
theorem slit_limit_of_oriented_residue
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {O L U P B : ι → ℂ}
    {δ R : ι → ℝ}
    {C : ℝ} {J T : ℂ}
    (hT : T ≠ 0)
    (hδ : Tendsto δ l (𝓝 0))
    (hR : Tendsto
      (fun n => (R n)⁻¹) l (𝓝 0))
    (herr : ∀ᶠ n in l,
      ‖O n‖ ≤ 8*Real.pi/R n ∧
      ‖U n‖ ≤ C*Real.sqrt (δ n) ∧
      ‖B n‖ ≤ C*Real.sqrt (δ n))
    (hleft : Tendsto L l (𝓝 J))
    (hright : Tendsto P l (𝓝 (-J)))
    (hfinite : ∀ᶠ n in l,
      O n+L n+U n-P n+B n =
        (2*(Real.pi:ℂ)*Complex.I)/T) :

    J/(2*(Real.pi:ℂ)*Complex.I) =
      (2*T)⁻¹ := by

  have hsmall :
      Tendsto (fun n => C*Real.sqrt (δ n))
        l (𝓝 0) := by

    have H :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        hδ

    simpa using
      (tendsto_const_nhds.mul H :
        Tendsto
          (fun n => C*Real.sqrt (δ n))
          l (𝓝 (C*Real.sqrt 0)))

  have hlarge :
      Tendsto (fun n => 8*Real.pi/R n)
        l (𝓝 0) := by

    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.mul hR :
        Tendsto
          (fun n => (8*Real.pi)*(R n)⁻¹)
          l (𝓝 ((8*Real.pi)*0)))

  have hO : Tendsto O l (𝓝 0) :=
    squeeze_zero_norm'
      (herr.mono fun _ h => h.1)
      hlarge

  have hU : Tendsto U l (𝓝 0) :=
    squeeze_zero_norm'
      (herr.mono fun _ h => h.2.1)
      hsmall

  have hB : Tendsto B l (𝓝 0) :=
    squeeze_zero_norm'
      (herr.mono fun _ h => h.2.2)
      hsmall

  have H :=
    (((hO.add hleft).add hU).sub hright).add hB

  have H' :
      Tendsto
        (fun n => O n+L n+U n-P n+B n)
        l (𝓝 ((2*(Real.pi:ℂ)*Complex.I)/T)) :=
    tendsto_const_nhds.congr'
      (hfinite.mono fun _ h => h.symm)

  have he : J+J =
      (2*(Real.pi:ℂ)*Complex.I)/T := by

    simpa only [zero_add,add_zero,sub_neg_eq_add]
      using tendsto_nhds_unique H H'

  have hπ : (Real.pi:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

  calc
    J/(2*(Real.pi:ℂ)*Complex.I) =
      (J+J)/(4*(Real.pi:ℂ)*Complex.I) := by
        field_simp [hπ,Complex.I_ne_zero] <;> ring

    _ = (2*T)⁻¹ := by
      rw [he]
      field_simp [hπ,hT,Complex.I_ne_zero] <;> ring


end

end Nuttall.DeficitI.SlitCauchyBounds

