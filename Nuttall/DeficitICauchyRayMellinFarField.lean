import Nuttall.DeficitICauchyUpwardRayOrientation

/-! Part I, §7: two upward Mellin tails with one far-field bound on both
banks, the actual Cauchy normalization, and a separate global moment
step. The strip input is abstract; its physical Mellin instance is
supplied by the independent Mellin weight certificate. -/
namespace Nuttall.DeficitI

open Complex MeasureTheory Set

noncomputable section

/-- A fixed positive strip radius is available whenever the vertical
line itself has strict scaled clearance. -/
theorem cauchyD7_positive_strip_radius {a d : ℝ} (hd : 0 < d) (ha : 1 < d*a) :
    0 < (a-1/d)/2 ∧ 1 < d*(a-(a-1/d)/2) := by
  have H := (div_lt_iff₀ hd).mpr (show (1:ℝ) < a*d by simpa only [mul_comm] using ha)
  have hdiv : d*(1/d) = 1 := by rw [mul_one_div,div_self hd.ne']
  have he : d*(a-(a-1/d)/2) = (d*a+1)/2 := calc
    _ = d*a-(d*a-d*(1/d))/2 := by ring
    _ = _ := by linarith only [hdiv]
  rw [he]
  constructor <;> linarith

/-- Vertical point with signed (not outward) height. -/
def cauchyD7VerticalPoint (a y : ℝ) : ℂ := (a:ℂ)+(y:ℂ)*I

/-- Closed support of the two infinite vertical tails. Endpoints are
included although they do not contribute to the integrals. -/
def cauchyD7VerticalRays (a b : ℝ) : Set ℂ :=
  (cauchySeparatedLine (cauchyD7VerticalPoint a b) I) '' Ici 0 ∪
  (cauchySeparatedLine (cauchyD7VerticalPoint a (-b)) (-I)) '' Ici 0

def cauchyD7UpwardUpper (a b : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∫ y in Ioi b, I*F (cauchyD7VerticalPoint a y)/(cauchyD7VerticalPoint a y-w)

def cauchyD7UpwardLower (a b : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∫ y in Iio (-b), I*F (cauchyD7VerticalPoint a y)/(cauchyD7VerticalPoint a y-w)

/-- Normalized sum of the actual upward ray contributions. -/
def cauchyD7UpwardVerticalTails (a b : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  cauchyArcCauchyScale 1*(cauchyD7UpwardUpper a b F w+cauchyD7UpwardLower a b F w)

/-- One common constant controls the actual integrals individually
as well as their normalized sum. There is NO positive lower bound on
the target's horizontal distance from either bank. -/
theorem cauchyD7_upwardVerticalTails_farField_of_strip
    {a b r A : ℝ} {F : ℂ → ℂ}
    (hr : 0 < r) (hA : 0 ≤ A)
    (hF : AnalyticOnNhd ℂ F {z : ℂ | |z.re-a| ≤ r})
    (hA' : ∀ z : ℂ, |z.re-a| ≤ r → 1 ≤ |z.im| → ‖F z‖ ≤ A/|z.im|^2) :
    ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧
      ∀ w : ℂ, R ≤ ‖w‖ → w ∉ cauchyD7VerticalRays a b →
        ‖cauchyD7UpwardUpper a b F w‖ + ‖cauchyD7UpwardLower a b F w‖ ≤ K/‖w‖ ∧
        ‖cauchyD7UpwardVerticalTails a b F w‖ ≤ (‖cauchyArcCauchyScale 1‖*K)/‖w‖ := by
  let oUp := cauchyD7VerticalPoint a b
  let oDown := cauchyD7VerticalPoint a (-b)
  let T (o : ℂ) := 2*(|o.im|+r+1)
  let B : ℝ := ‖I‖*max (4*A) ((4*A)/r)
  let R (o : ℂ) := 2*‖o‖+4*(T o+1)
  let K (o : ℂ) (σ : ℝ) :=
    8*(∫ s in Ioi 0, ‖cauchyRayPhysicalDensity o σ I F s‖)+(24+4*Real.pi)*B
  have hT (o : ℂ) : 0 ≤ T o := by dsimp [T]; positivity
  have hR (o : ℂ) : 0 < R o := by dsimp [R]; positivity [hT o]
  have hB : 0 ≤ B := by exact mul_nonneg (norm_nonneg _) (le_trans (by positivity) (le_max_left _ _))
  have hK (o : ℂ) (σ : ℝ) : 0 ≤ K o σ := by
    dsimp [K]
    exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _))
      (mul_nonneg (by positivity [Real.pi_pos]) hB)
  have hre (y : ℝ) : (cauchyD7VerticalPoint a y).re = a := by
    simp [cauchyD7VerticalPoint,Complex.add_re,Complex.mul_re]
  have hSingle {o : ℂ} {σ : ℝ} (ho : o.re = a) (hσ : σ = 1 ∨ σ = -1)
      {w : ℂ} (hw : R o ≤ ‖w‖)
      (hoff : w ∉ (cauchySeparatedLine o ((σ : ℂ)*I)) '' Ici 0) :
      ‖cauchySourceTransform cauchyRayMeasure (cauchySeparatedLine o ((σ : ℂ)*I))
        (cauchyRayPhysicalDensity o σ I F) w‖ ≤ K o σ/‖w‖ := by
    have H := cauchyRayPhysicalDensity_farFieldData_of_strip (κ := I) hσ hr hA
      (show AnalyticOnNhd ℂ F {z : ℂ | |z.re-o.re| ≤ r} by rwa [ho])
      (fun z hz hy => hA' z (by simpa only [ho] using hz) hy)
    exact cauchySourceTransform_verticalRay_farField_absolute H hσ hw hoff
  refine ⟨max (R oUp) (R oDown),K oUp 1+K oDown (-1),
    (hR oUp).trans_le (le_max_left _ _),add_nonneg (hK _ _) (hK _ _),?_⟩
  intro w hw hOff
  have hU (h : w ∈ (cauchySeparatedLine oUp I) '' Ici 0) : False := hOff (Or.inl h)
  have hD (h : w ∈ (cauchySeparatedLine oDown (-I)) '' Ici 0) : False := hOff (Or.inr h)
  have huRaw := hSingle (o := oUp) (σ := 1) (hre b) (.inl rfl)
    ((le_max_left _ (R oDown)).trans hw)
    (fun h => hU (by simpa only [Complex.ofReal_one,one_mul] using h))
  have hdRaw := hSingle (o := oDown) (σ := -1) (hre (-b)) (.inr rfl)
    ((le_max_right (R oUp) _).trans hw)
    (fun h => hD (by simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] using h))
  obtain ⟨eU,eD⟩ := cauchySourceTransform_upwardVerticalRay_pair a b F w
  have hu : ‖cauchyD7UpwardUpper a b F w‖ ≤ K oUp 1/‖w‖ := by
    simpa only [cauchyD7UpwardUpper,cauchyD7VerticalPoint,oUp,eU,Complex.ofReal_one,one_mul] using huRaw
  have hd : ‖cauchyD7UpwardLower a b F w‖ ≤ K oDown (-1)/‖w‖ := by
    simpa only [cauchyD7UpwardLower,cauchyD7VerticalPoint,oDown,eD,Complex.ofReal_neg,
      Complex.ofReal_one,neg_mul,one_mul] using hdRaw
  have hs : ‖cauchyD7UpwardUpper a b F w‖+‖cauchyD7UpwardLower a b F w‖ ≤
      (K oUp 1+K oDown (-1))/‖w‖ := by
    rw [add_div]
    exact add_le_add hu hd
  refine ⟨hs,?_⟩
  rw [cauchyD7UpwardVerticalTails,norm_mul]
  calc
    _ ≤ ‖cauchyArcCauchyScale 1‖*((K oUp 1+K oDown (-1))/‖w‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans hs) (norm_nonneg _)
    _ = _ := by ring

/-- Choose the fixed strip only from the strict scaled Mellin
clearance. The unproved physics is just a bound on every admissible
strip, not a directional bound for target points off the contour. -/
theorem cauchyD7_upwardVerticalTails_farField_of_clearance
    {a b d : ℝ} {F : ℂ → ℂ} (hd : 0 < d) (ha : 1 < d*a)
    (hStrip : ∀ r > 0, 1 < d*(a-r) →
      AnalyticOnNhd ℂ F {z : ℂ | |z.re-a| ≤ r} ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, |z.re-a| ≤ r → 1 ≤ |z.im| → ‖F z‖ ≤ A/|z.im|^2) :
    ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧
      ∀ w : ℂ, R ≤ ‖w‖ → w ∉ cauchyD7VerticalRays a b →
        ‖cauchyD7UpwardUpper a b F w‖ + ‖cauchyD7UpwardLower a b F w‖ ≤ K/‖w‖ ∧
        ‖cauchyD7UpwardVerticalTails a b F w‖ ≤ (‖cauchyArcCauchyScale 1‖*K)/‖w‖ := by
  obtain ⟨hr,hclear⟩ := cauchyD7_positive_strip_radius hd ha
  obtain ⟨hF,A,hA,hB⟩ := hStrip _ hr hclear
  exact cauchyD7_upwardVerticalTails_farField_of_strip hr hA hF hB

/-- The compact part needs only a bounded source and L¹ density. This
uses an actual distance gap, not an estimate near a vertical bank. -/
theorem cauchyD7_boundedContribution_farField
    {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {γ g : ι → ℂ} {M : ℝ} {w : ℂ}
    (hγ : Measurable γ) (hg : Integrable g μ)
    (hBound : ∀ᵐ t ∂μ, ‖γ t‖ ≤ M)
    (hw : 0 < ‖w‖) (hR : 2*M ≤ ‖w‖) :
    Integrable (fun t => g t/(γ t-w)) μ ∧
      ‖cauchyArcCauchyScale 1 * cauchySourceTransform μ γ g w‖ ≤
        (2*‖cauchyArcCauchyScale 1‖*(∫ t, ‖g t‖ ∂μ))/‖w‖ := by
  have hgap : ∀ᵐ t ∂μ, ‖w‖/2 ≤ ‖γ t-w‖ := by
    filter_upwards [hBound] with t ht
    have H := norm_add_le (w-γ t) (γ t)
    rw [sub_add_cancel,norm_sub_rev] at H
    linarith only [H,ht,hR]
  have H := cauchySourceTransform_integrable_norm_of_gap hγ hg (by positivity : 0 < ‖w‖/2) hgap
  refine ⟨H.1,?_⟩
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left H.2 (norm_nonneg _)).trans_eq (by ring)

/-- Global moment cancellation with physical ray tails. The bounded
part and the two rays are a decomposition of the WEIGHTED remainder.
No moment is required to vanish on the rays separately. -/
theorem cauchyD7_globalMoments_farField_of_tail_split
    {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {γ g : ι → ℂ} {p : ℕ} {a b R₀ K₀ : ℝ} {F B : ℂ → ℂ}
    (hR₀ : 0 < R₀) (hK₀ : 0 ≤ K₀)
    (hRays : cauchyD7VerticalRays a b ⊆ range γ)
    (hMom : ∀ j < p, Integrable (fun t => (γ t)^j*g t) μ ∧
      (∫ t, (γ t)^j*g t ∂μ) = 0)
    (hRow : ∀ w : ℂ, R₀ ≤ ‖w‖ → w ∉ range γ →
      ∀ j ≤ p, Integrable (fun t => (γ t)^j*g t/(γ t-w)) μ)
    (hB : ∀ w : ℂ, R₀ ≤ ‖w‖ → w ∉ range γ → ‖B w‖ ≤ K₀/‖w‖)
    (hSplit : ∀ w : ℂ, R₀ ≤ ‖w‖ → w ∉ range γ →
      cauchyArcCauchyScale 1 * cauchySourceTransform μ γ (fun t => (γ t)^p*g t) w =
        B w+cauchyD7UpwardVerticalTails a b F w)
    (hTail : ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧
      ∀ w : ℂ, R ≤ ‖w‖ → w ∉ cauchyD7VerticalRays a b →
        ‖cauchyD7UpwardVerticalTails a b F w‖ ≤ K/‖w‖) :
    ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧
      ∀ w : ℂ, R ≤ ‖w‖ → w ∉ range γ →
        ‖cauchyArcCauchyScale 1 * cauchySourceTransform μ γ g w‖ ≤ K/‖w‖^(p+1) := by
  obtain ⟨R,K,hR,hK,ht⟩ := hTail
  refine ⟨max R₀ R,K₀+K,hR₀.trans_le (le_max_left _ _),add_nonneg hK₀ hK,?_⟩
  intro w hw ho
  have hw₀ := (le_max_left R₀ R).trans hw
  have hwR := (le_max_right R₀ R).trans hw
  have hwpos := hR₀.trans_le hw₀
  have hne : w ≠ 0 := norm_ne_zero_iff.mp hwpos.ne'
  have hgap : ∀ᵐ t ∂μ, γ t-w ≠ 0 := ae_of_all _ fun t h =>
    ho ⟨t,sub_eq_zero.mp h⟩
  rw [cauchySourceTransform_eq_div_pow_of_zero_moments hne hgap (hRow w hw₀ ho) hMom,
    ← mul_div_assoc,hSplit w hw₀ ho,norm_div,norm_pow]
  calc
    _ ≤ (K₀/‖w‖+K/‖w‖)/‖w‖^p :=
      div_le_div_of_nonneg_right ((norm_add_le _ _).trans
        (add_le_add (hB w hw₀ ho) (ht w hwR (fun hh => ho (hRays hh))))) (by positivity)
    _ = _ := by rw [← add_div,div_div,pow_succ']

end
end Nuttall.DeficitI
