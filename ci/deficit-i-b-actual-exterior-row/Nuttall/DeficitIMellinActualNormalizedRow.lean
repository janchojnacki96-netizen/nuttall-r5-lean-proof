import Nuttall.DeficitIComplexActualMellinD7Row
import Nuttall.DeficitIPhysicalGSelectedInfinity

/-! Fixed-row infinity normalization in §7, before any boundary
jump or lens step. The same exponential is used with opposite
powers in the two entries. -/
namespace Nuttall.DeficitI

open Complex MeasureTheory Set Filter Bornology
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.HomogeneousRow
open scoped Topology BigOperators

noncomputable section

set_option autoImplicit false

/-- The single diagonal normalization of §7. Its inverse, not a
new logarithmic branch choice, is used for the first entry. -/
def physicalMellinOuterExponential (a b u h R lam ε q : ℝ)
    (χ : ℝ → ℝ) (ell w : ℂ) : ℂ :=
  let v := ((a : ℂ) - w + curvedRoot a b χ w) / (2*(u:ℂ))
  Complex.exp ((q:ℂ)*(localG u h R lam ε w v-ell/2))

/-- The second entry of the unnormalized row is the literal
Cauchy transform of the original coefficient vector, with the
orientation and 1/(2πi) already fixed by D1 and D7. -/
def physicalMellinY₂ (q p : ℕ) (a b d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (w : ℂ) : ℂ :=
  cauchyArcCauchyScale 1*cauchySourceTransform volume (physicalMomentPoint a b χ)
    (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)) w

/-- The literal row U=Y exp[-q(G-ell/2)σ₃]. -/
def physicalMellinNormalizedRow (q p : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell w : ℂ) : ℂ × ℂ :=
  let e := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w
  ((kernelPolynomial c).eval w/e,physicalMellinY₂ q p a b d ε χ c w*e)

/-- The fixed constant exp(-q ell/2) survives at infinity; it
does not cancel unless ell has been chosen to be zero. -/
theorem physicalMellinOuterExponential_ratio_tendsto
    {a b u h R lam ε q : ℝ} {χ : ℝ → ℝ} {p : ℕ}
    (hb : 0 < b) (hu : 0 < u) (hh : 0 < h)
    (hb₂ : b^2 = 4*u*h) (hp : q*lam = p)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y) (ell : ℂ) :
    Tendsto (fun w : ℂ => physicalMellinOuterExponential a b u h R lam ε q χ ell w / w^p)
      (cocompact ℂ) (𝓝 (Complex.exp (-(q:ℂ)*(ell/2)))) := by
  let v (w : ℂ) := ((a : ℂ)-w+curvedRoot a b χ w)/(2*(u:ℂ))
  let f (w : ℂ) := Complex.exp ((q:ℂ)*localG u h R lam ε w (v w))/w^p
  let z := Complex.exp (-(q:ℂ)*(ell/2))
  have hf : Tendsto f (cocompact ℂ) (𝓝 1) :=
    physical_curvedG_exp_ratio_at_infinity hb hu hh hb₂ hp hc hχ
  have hF : Tendsto (fun w => z*f w) (cocompact ℂ) (𝓝 z) := by
    simpa only [mul_one] using ((tendsto_const_nhds (x:=z)).mul hf)
  apply hF.congr'
  apply Filter.Eventually.of_forall
  intro w
  have he : (q:ℂ)*(localG u h R lam ε w (v w)-ell/2) =
      -(q:ℂ)*(ell/2)+(q:ℂ)*localG u h R lam ε w (v w) := by ring
  change z*f w=Complex.exp ((q:ℂ)*(localG u h R lam ε w (v w)-ell/2))/w^p
  rw [he,Complex.exp_add]
  simp only [z,f,mul_div_assoc]

private theorem kernelPolynomial_div_pow_bound {p : ℕ} (hp : 0 < p)
    (c : Fin p → ℂ) {w : ℂ} (hw : 1≤‖w‖) :
    ‖(kernelPolynomial c).eval w/w^p‖ ≤ (∑ j : Fin p, ‖c j‖)/‖w‖ := by
  let K : ℝ := ∑ j : Fin p, ‖c j‖
  have hP : ‖(kernelPolynomial c).eval w‖≤K*‖w‖^(p-1) := by
    rw [kernelPolynomial_eval]
    calc
      ‖∑ j : Fin p, c j*w^j.val‖ ≤ ∑ j : Fin p, ‖c j*w^j.val‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin p, ‖c j‖ * ‖w‖^(p-1) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul,norm_pow]
        have hj : j.val≤p-1 := by have H := j.isLt; omega
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hj) (norm_nonneg _)
      _ = K*‖w‖^(p-1) := by rw [Finset.sum_mul]
  have hwpos : 0<‖w‖ := zero_lt_one.trans_le hw
  have hs : ‖w‖^p=‖w‖^(p-1)*‖w‖ := by
    simpa only [Nat.sub_add_cancel (Nat.succ_le_of_lt hp)] using (pow_succ ‖w‖ (p-1))
  rw [norm_div,norm_pow]
  change ‖(kernelPolynomial c).eval w‖/‖w‖^p≤K/‖w‖
  calc
    _ ≤ (K*‖w‖^(p-1))/‖w‖^p := div_le_div_of_nonneg_right hP (by positivity)
    _ = K/‖w‖ := by rw [hs]; field_simp [hwpos.ne'] <;> ring

/-- On the same D1/D7 row and same actual tube, both normalized
entries have an all-direction O(1/|w|) bound off the joined source.
The constants are fixed-row constants. This makes no statement
about bank traces or about uniformity as q or p grows. -/
theorem actual_mellin_normalizedRow_decay_of_D7
    {q p : ℕ} (hp : 0<p) {a b u h R lam d ε Xr L η B G : ℝ}
    {χ : ℝ→ℝ} {U V W : Set ℂ} (DP : PhaseData a b u h R lam ε)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ)
    (hFar : ∃ RF KF : ℝ, 0<RF ∧ 0≤KF ∧
      ∀ w : ℂ, RF≤‖w‖ → w∉range (physicalMomentPoint a b χ) →
        ‖physicalMellinY₂ q p a b d ε χ c w‖≤KF/‖w‖^(p+1)) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ w : ℂ in cocompact ℂ,
      w∉range (physicalMomentPoint a b χ) →
      ‖(physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w).1‖≤C/‖w‖ ∧
      ‖(physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w).2‖≤C/‖w‖ := by
  obtain ⟨RF,KF,hRF,hKF,hF⟩ := hFar
  let E (w : ℂ) := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w
  let H (w : ℂ) := E w/w^p
  let z := Complex.exp (-((q:ℝ):ℂ)*(ell/2))
  let KP : ℝ := ∑ j : Fin p, ‖c j‖
  let A : ℝ := ‖z⁻¹‖+1
  let B₁ : ℝ := ‖z‖+1
  have hKP : 0≤KP := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hA : 0≤A := by dsimp [A]; positivity
  have hB₁ : 0≤B₁ := by dsimp [B₁]; positivity
  have hH : Tendsto H (cocompact ℂ) (𝓝 z) :=
    physicalMellinOuterExponential_ratio_tendsto DP.b_pos DP.u_pos DP.h_pos DP.b_sq hDegree
      HS.graph.graph_cont (fun y hy => (HS.graph.graph_value y hy).1) ell
  have hz : z≠0 := Complex.exp_ne_zero _
  have hHN : ∀ᶠ w : ℂ in cocompact ℂ, ‖H w-z‖<1 := by
    simpa only [Metric.mem_ball,dist_eq_norm] using
      hH.eventually (Metric.ball_mem_nhds z (by norm_num : (0:ℝ)<1))
  have hHIN : ∀ᶠ w : ℂ in cocompact ℂ, ‖(H w)⁻¹-z⁻¹‖<1 := by
    simpa only [Metric.mem_ball,dist_eq_norm] using
      (hH.inv₀ hz).eventually (Metric.ball_mem_nhds z⁻¹ (by norm_num : (0:ℝ)<1))
  have hLarge : ∀ᶠ w : ℂ in cocompact ℂ, max 1 RF≤‖w‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  refine ⟨KP*A+KF*B₁,add_nonneg (mul_nonneg hKP hA) (mul_nonneg hKF hB₁),?_⟩
  filter_upwards [hLarge,hHN,hHIN] with w hw hwH hwHI
  intro hwOff
  have hw1 : 1≤‖w‖ := (le_max_left _ _).trans hw
  have hwpos : 0<‖w‖ := zero_lt_one.trans_le hw1
  have hw0 : w≠0 := norm_ne_zero_iff.mp hwpos.ne'
  have hE0 : E w≠0 := Complex.exp_ne_zero _
  have hB'w : ‖H w‖≤B₁ := by
    calc
      ‖H w‖ ≤ ‖H w-z‖+‖z‖ := by
        simpa only [sub_add_cancel] using (norm_add_le (H w-z) z)
      _ ≤ B₁ := by dsimp [B₁]; linarith only [hwH]
  have hA'w : ‖(H w)⁻¹‖≤A := by
    calc
      ‖(H w)⁻¹‖≤‖(H w)⁻¹-z⁻¹‖+‖z⁻¹‖ := by
        simpa only [sub_add_cancel] using (norm_add_le ((H w)⁻¹-z⁻¹) z⁻¹)
      _ ≤ A := by dsimp [A]; linarith only [hwHI]
  have hP := kernelPolynomial_div_pow_bound hp c hw1
  let Y₂ := physicalMellinY₂ q p a b d ε χ c w
  have hFY : ‖Y₂‖≤KF/‖w‖^(p+1) := hF w ((le_max_right _ _).trans hw) hwOff
  have hY : ‖Y₂*w^p‖≤KF/‖w‖ := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ (KF/‖w‖^(p+1))*‖w‖^p := mul_le_mul_of_nonneg_right hFY (by positivity)
      _ = KF/‖w‖ := by rw [pow_succ]; field_simp [hwpos.ne'] <;> ring
  change ‖(kernelPolynomial c).eval w/E w‖≤(KP*A+KF*B₁)/‖w‖ ∧
    ‖Y₂*E w‖≤(KP*A+KF*B₁)/‖w‖
  have hEq₁ : (kernelPolynomial c).eval w/E w =
      ((kernelPolynomial c).eval w/w^p)*(H w)⁻¹ := by
    dsimp only [H]
    rw [inv_div]
    field_simp [pow_ne_zero _ hw0,hE0] <;> ring
  have hEq₂ : Y₂*E w=(Y₂*w^p)*H w := by
    dsimp only [H]
    field_simp [pow_ne_zero _ hw0] <;> ring
  constructor
  · rw [hEq₁,norm_mul]
    calc
      _ ≤ (KP/‖w‖)*A :=
        mul_le_mul hP hA'w (norm_nonneg _) (div_nonneg hKP (norm_nonneg _))
      _ = KP*A/‖w‖ := by ring
      _ ≤ (KP*A+KF*B₁)/‖w‖ :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hKF hB₁)) hwpos.le
  · rw [hEq₂,norm_mul]
    calc
      _ ≤ (KF/‖w‖)*B₁ :=
        mul_le_mul hY hB'w (norm_nonneg _) (div_nonneg hKF (norm_nonneg _))
      _ = KF*B₁/‖w‖ := by ring
      _ ≤ (KP*A+KF*B₁)/‖w‖ :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hKP hA)) hwpos.le

end

#print axioms Nuttall.DeficitI.physicalMellinOuterExponential_ratio_tendsto
#print axioms Nuttall.DeficitI.actual_mellin_normalizedRow_decay_of_D7

end Nuttall.DeficitI
