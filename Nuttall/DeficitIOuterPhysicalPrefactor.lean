import Nuttall.DeficitIOuterModel
import Nuttall.DeficitICurvedQuarterRoot
import Mathlib.Analysis.Matrix.Normed
import Nuttall.DeficitISzegoInfinity
import Nuttall.DeficitISzegoLocalTubeBound
import Nuttall.DeficitISzegoPhysicalTube

/-! The two exterior lens edges use the same lower triangular jump.
All matrix norms in this file are maximum absolute row sums, as in
the D9 scalar budget. The separate Hilbert-row adapter adds √2. -/
namespace Nuttall.DeficitI.OuterPhysicalPrefactor

open Complex Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.OuterModel
open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-- This is the matrix norm of the D9 jump bound, not an operator norm
on Euclidean rows. The latter is handled by the existing D8 adapter. -/
theorem mat2_norm_eq_max_row_sum (A : Mat2) :
    ‖A‖ = max (‖A 0 0‖+‖A 0 1‖) (‖A 1 0‖+‖A 1 1‖) := by
  rw [Matrix.linfty_opNorm_def,Finset.univ_fin2,Finset.sup_insert,Finset.sup_singleton]
  simp only [Finset.sum_insert (by decide : (0:Fin 2) ∉ ({1}:Finset (Fin 2))),
    Finset.sum_singleton,NNReal.coe_max,NNReal.coe_add,coe_nnnorm]

theorem outerBasis_norm_eq : ‖outerBasis‖ = 2 := by
  rw [mat2_norm_eq_max_row_sum]
  norm_num [outerBasis,Complex.norm_I]

theorem outerBasisInv_norm_eq : ‖outerBasisInv‖ = 1 := by
  rw [mat2_norm_eq_max_row_sum]
  norm_num [outerBasisInv,norm_mul,Complex.norm_I]

private theorem gaugeInv_norm_le {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ B) (hzi : ‖z⁻¹‖ ≤ B) :
    ‖gaugeInv z‖ ≤ B := by
  simpa [mat2_norm_eq_max_row_sum,gaugeInv] using (max_le_iff.mpr ⟨hz,hzi⟩)

private theorem gauge_norm_le {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ B) (hzi : ‖z⁻¹‖ ≤ B) :
    ‖gauge z‖ ≤ B := by
  simpa [mat2_norm_eq_max_row_sum,JumpAlgebra.gauge] using (max_le_iff.mpr ⟨hzi,hz⟩)

theorem outer0_norm_le {g : ℂ} {G : ℝ} (hg : ‖g‖ ≤ G) (hgi : ‖g⁻¹‖ ≤ G) :
    ‖outer0 g‖ ≤ 2*G := by
  unfold outer0
  calc
    _ ≤ (‖outerBasis‖*‖gaugeInv g‖)*‖outerBasisInv‖ :=
      (Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 2*G := by
      rw [outerBasis_norm_eq,outerBasisInv_norm_eq,mul_one]
      exact mul_le_mul_of_nonneg_left (gaugeInv_norm_le hg hgi) (by norm_num)

/-- A deliberately uniform bound for both factors in the conjugation.
Its constants are in the same row-sum norm as the manuscript. -/
theorem outerModel_norms_le {dinf g d : ℂ} {I0 D0 G : ℝ}
    (hi : ‖dinf‖ ≤ I0) (hii : ‖dinf⁻¹‖ ≤ I0)
    (hd : ‖d‖ ≤ D0) (hdi : ‖d⁻¹‖ ≤ D0)
    (hg : ‖g‖ ≤ G) (hgi : ‖g⁻¹‖ ≤ G) :
    ‖outerModel dinf g d‖ ≤ 2*I0*D0*G ∧
    ‖outerModelInv dinf g d‖ ≤ 2*I0*D0*G := by
  have generic (A B C : Mat2) (x y z : ℝ)
      (hx : ‖A‖ ≤ x) (hy : ‖B‖ ≤ y) (hz : ‖C‖ ≤ z) :
      ‖A*B*C‖ ≤ x*y*z := by
    refine (Matrix.linfty_opNorm_mul _ _).trans ?_
    exact mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)))
      hz (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hx) ((norm_nonneg _).trans hy))
  constructor
  · have H := generic (gaugeInv dinf) (outer0 g) (gauge d) I0 (2*G) D0
      (gaugeInv_norm_le hi hii) (outer0_norm_le hg hgi) (gauge_norm_le hd hdi)
    exact H.trans_eq (by ring)
  · have H := generic (gaugeInv d) (outer0 g⁻¹) (gauge dinf) D0 (2*G) I0
      (gaugeInv_norm_le hd hdi) (outer0_norm_le hgi (by simpa only [inv_inv] using hg))
      (gauge_norm_le hi hii)
    exact H.trans_eq (by ring)

/-- A real fourth-root envelope, with a square that is exactly the
factor at the lens-jump scale. -/
def quarterLensBound (m R ρ : ℝ) : ℝ := Real.sqrt (Real.sqrt ((R/m)/ρ))

theorem quarterLensBound_sq {m R ρ : ℝ} (hm : 0 < m) (hR : 0 < R) (_hρ : 0 < ρ) :
    quarterLensBound m R ρ ^ 2 = Real.sqrt (R/m)/Real.sqrt ρ := by
  rw [quarterLensBound,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sqrt_div (by positivity)]

theorem quarterLensBound_eq_ratio {m R ρ : ℝ} (hm : 0 < m) (hR : 0 < R) :
    quarterLensBound m R ρ = Real.sqrt (Real.sqrt (R/m))/Real.sqrt (Real.sqrt ρ) := by
  rw [quarterLensBound,Real.sqrt_div (by positivity : 0 ≤ R/m),
    Real.sqrt_div (Real.sqrt_nonneg _)]

/-- The actual two branches have the same quantitative envelope,
because both satisfy the exact fourth-power identity. Both endpoint
distances must have their own positive lower bound. -/
theorem curvedGamma_and_inv_le_of_tip_distances
    {a b m R ρ : ℝ} {χ : ℝ → ℝ} {w : ℂ} (hm : 0 < m) (hR : 0 < R) (hρ : 0 < ρ)
    (hAlo : m*ρ ≤ ‖w-cartPoint a b‖) (hBlo : m*ρ ≤ ‖w-cartPoint a (-b)‖)
    (hAhi : ‖w-cartPoint a b‖ ≤ R) (hBhi : ‖w-cartPoint a (-b)‖ ≤ R) :
    ‖curvedGamma a b χ w‖ ≤ quarterLensBound m R ρ ∧
    ‖(curvedGamma a b χ w)⁻¹‖ ≤ quarterLensBound m R ρ := by
  let A := cartPoint a b
  let B := cartPoint a (-b)
  let γ := curvedGamma a b χ w
  have hmin : 0 < m*ρ := mul_pos hm hρ
  have hA : w ≠ A := sub_ne_zero.mp (norm_pos_iff.mp (hmin.trans_le hAlo))
  have hB : w ≠ B := sub_ne_zero.mp (norm_pos_iff.mp (hmin.trans_le hBlo))
  have hpow : γ^4 = (w-A)/(w-B) := curvedGamma_fourth hA hB
  have H (x y : ℝ) (hx : x ≤ R) (hy : m*ρ ≤ y) : x/y ≤ (R/m)/ρ := by
    rw [div_div]
    exact (div_le_div_of_nonneg_right hx (hmin.le.trans hy)).trans
      (div_le_div_of_nonneg_left hR.le hmin hy)
  have hQ : quarterLensBound m R ρ ^ 4 = (R/m)/ρ := by
    rw [show quarterLensBound m R ρ ^ 4 = (quarterLensBound m R ρ ^ 2)^2 by ring,
      quarterLensBound,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  have he (z : ℂ) (hz : ‖z‖^4 ≤ (R/m)/ρ) : ‖z‖ ≤ quarterLensBound m R ρ := by
    apply le_of_not_gt
    intro ht
    have H' := pow_lt_pow_left₀ ht (by unfold quarterLensBound; positivity) (by norm_num : 4 ≠ 0)
    exact (not_lt_of_ge (hz.trans_eq hQ.symm)) H'
  constructor
  · apply he
    rw [← norm_pow,hpow,norm_div]
    exact H _ _ hAhi hBlo
  · apply he
    rw [← norm_pow,inv_pow,hpow,inv_div,norm_div]
    exact H _ _ hBhi hAlo

/-- z E₂₁, not the full unipotent jump. -/
def lensNilpotent (z : ℂ) : Mat2 := !![0,0;z,0]

theorem lensNilpotent_norm (z : ℂ) : ‖lensNilpotent z‖ = ‖z‖ := by
  rw [mat2_norm_eq_max_row_sum]
  simp [lensNilpotent,norm_nonneg]

theorem lower_sub_one_lensNilpotent (z : ℂ) : lower z-1 = lensNilpotent z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower,lensNilpotent,Matrix.one_fin_two]

def outerLensDelta (dinf g d f φ : ℂ) (q : ℝ) : Mat2 :=
  outerModel dinf g d * lensNilpotent (f⁻¹*Complex.exp (-(q:ℂ)*φ)) * outerModelInv dinf g d

/-- Transporting the physical lower triangular jump gives I+Δ, with
the same sign of the E₂₁ coefficient on both upward lens edges. -/
theorem outerLensDelta_eq_conjugated_lower_sub_one
    {dinf g d f φ : ℂ} {q : ℝ} (hi : dinf ≠ 0) (hg : g ≠ 0) (hd : d ≠ 0) :
    outerLensDelta dinf g d f φ q =
      outerModel dinf g d * lower (f⁻¹*Complex.exp (-(q:ℂ)*φ)) * outerModelInv dinf g d-1 := by
  unfold outerLensDelta
  rw [← lower_sub_one_lensNilpotent,mul_sub,mul_one,sub_mul,
    (outerModel_inverse dinf g d hi hg hd).1]

def lensJumpPrefactor (I0 D0 F0 m R : ℝ) : ℝ := 4*(I0*D0)^2*F0*Real.sqrt (R/m)

/-- Quantitative physical lens contribution to the D9 four-way estimate.
Both physical edges share these hypotheses and this same constant. -/
theorem outerLensDelta_norm_le
    {dinf d f φ w : ℂ} {q aL a b m R ρ I0 D0 F0 : ℝ} {χ : ℝ → ℝ}
    (hq : 0 ≤ q) (hm : 0 < m) (hR : 0 < R) (hρ : 0 < ρ)
    (hAlo : m*ρ ≤ ‖w-cartPoint a b‖) (hBlo : m*ρ ≤ ‖w-cartPoint a (-b)‖)
    (hAhi : ‖w-cartPoint a b‖ ≤ R) (hBhi : ‖w-cartPoint a (-b)‖ ≤ R)
    (hi : ‖dinf‖ ≤ I0) (hii : ‖dinf⁻¹‖ ≤ I0)
    (hd : ‖d‖ ≤ D0) (hdi : ‖d⁻¹‖ ≤ D0)
    (hf : ‖f⁻¹‖ ≤ F0) (hφ : aL*ρ^(3/2:ℝ) ≤ φ.re) :
    ‖outerLensDelta dinf (curvedGamma a b χ w) d f φ q‖ ≤
      (lensJumpPrefactor I0 D0 F0 m R/Real.sqrt ρ)*Real.exp (-(q*aL*ρ^(3/2:ℝ))) := by
  let γ := curvedGamma a b χ w
  let G := quarterLensBound m R ρ
  let B := 2*I0*D0*G
  let E := Real.exp (-(q*aL*ρ^(3/2:ℝ)))
  obtain ⟨hg,hgi⟩ := curvedGamma_and_inv_le_of_tip_distances (χ:=χ) hm hR hρ hAlo hBlo hAhi hBhi
  obtain ⟨hN,hNi⟩ := outerModel_norms_le hi hii hd hdi hg hgi
  have hF0 : 0 ≤ F0 := (norm_nonneg _).trans hf
  have hB : 0 ≤ B := (norm_nonneg (outerModel dinf γ d)).trans hN
  have he : ‖Complex.exp (-(q:ℂ)*φ)‖ ≤ E := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hφ hq]
  have hz : ‖lensNilpotent (f⁻¹*Complex.exp (-(q:ℂ)*φ))‖ ≤ F0*E := by
    rw [lensNilpotent_norm,norm_mul]
    exact mul_le_mul hf he (norm_nonneg _) hF0
  have hΔ : ‖outerLensDelta dinf γ d f φ q‖ ≤ B*(F0*E)*B := by
    unfold outerLensDelta
    refine (Matrix.linfty_opNorm_mul _ _).trans ?_
    apply mul_le_mul _ hNi (norm_nonneg _) (mul_nonneg hB (mul_nonneg hF0 (Real.exp_pos _).le))
    exact (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hN hz (norm_nonneg _) hB)
  refine hΔ.trans_eq ?_
  unfold B lensJumpPrefactor
  calc
    _ = (4*(I0*D0)^2*F0)*G^2*E := by ring
    _ = _ := by
      rw [show G^2 = _ from quarterLensBound_sq hm hR hρ]
      unfold E
      ring

open MeasureTheory
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoInfinity
open scoped Interval

private theorem outer_arc_mem_cut {b : ℝ} {χ : ℝ → ℝ} {y : ℝ}
    (hy : y ∈ Icc (-b) b) : cartPoint (χ y) y ∈ curvedCut b χ := by
  change (cartPoint (χ y) y).im ∈ Icc (-b) b ∧
    (cartPoint (χ y) y).re = χ (cartPoint (χ y) y).im
  rw [cartPoint_im,cartPoint_re]
  exact ⟨hy,rfl⟩

def szegoInfinityExponentCap (G L : ℝ) : ℝ := G*(L+1)/2

/-- The actual weighted numerator defining D∞ is integrable even
with the nonconvex B40 data. The exact arcsine mass gives G(L+1)/2
after the fixed 1/(2πi) factor. No new contour evaluation. -/
theorem szegoExponentInfinity_bound_of_local_data
    {a b Xr L η B G : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' g U V W) :
    IntervalIntegrable (szegoWeightedNumerator a b χ χ' g) volume (-b) b ∧
    ‖szegoExponentInfinity a b χ χ' g‖ ≤ szegoInfinityExponentCap G L := by
  let S (y : ℝ) := cartPoint (χ y) y
  let N := curvedCauchyNumerator a b χ χ'
  let Ψ := szegoWeightedNumerator a b χ χ' g
  let J := Ioo (-b) b
  have hh : -b ≤ b := by linarith only [D.graph.height_pos]
  have hN : IntegrableOn N J volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hh (by finiteness) (by finiteness)).mp
      D.numerator_intervalIntegrable
  have hS : ContinuousOn S J := by
    unfold S cartPoint J
    exact (Complex.continuous_ofReal.comp_continuousOn (D.graph.graph_cont.mono Ioo_subset_Icc_self)).add
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  have cut {y : ℝ} (hy : y ∈ J) : S y ∈ U :=
    D.cut_subset (outer_arc_mem_cut ⟨hy.1.le,hy.2.le⟩)
  have hG : ContinuousOn (fun y => g (S y)) J :=
    D.analytic.continuousOn.comp hS (fun _ hy => D.tube_subset (cut hy))
  have hbd : ∀ᵐ y ∂volume.restrict J, ‖g (S y)‖ ≤ G := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
    exact D.value_bound _ (cut hy)
  have hi : IntervalIntegrable Ψ volume (-b) b := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hh (by finiteness) (by finiteness)).mpr
    have H := hN.mul_bdd (hG.aestronglyMeasurable measurableSet_Ioo) hbd
    have He : Ψ = fun y => N y*g (S y) := by
      funext y
      exact mul_comm _ _
    rwa [He]
  refine ⟨hi,?_⟩
  have hMass := (arcsineWeight_integrable D.graph.height_pos).const_mul (G*(L+1))
  have hbd' : ‖∫ y in (-b)..b, Ψ y‖ ≤ (G*(L+1))*Real.pi :=
    calc
      _ ≤ ∫ y in (-b)..b, ‖Ψ y‖ := intervalIntegral.norm_integral_le_integral_norm hh
      _ ≤ ∫ y in (-b)..b, (G*(L+1))*arcsineWeight b y :=
        intervalIntegral.integral_mono_on_of_le_Ioo hh hi.norm hMass (by
          intro y hy
          change ‖g (S y)*N y‖ ≤ _
          rw [norm_mul]
          have hA := curvedCauchyNumerator_arcsine_bound D.graph.height_pos hy
            (D.graph.graph_value y hy).1 (D.graph.graph_deriv_bound y hy)
          calc
            _ ≤ G*((L+1)*arcsineWeight b y) :=
              mul_le_mul (D.value_bound _ (cut hy)) hA (norm_nonneg _) D.value_nonneg
            _ = _ := by ring)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,arcsineWeight_intervalIntegral D.graph.height_pos]
  have hc : ‖(2:ℂ)*(Real.pi:ℂ)*I‖ = 2*Real.pi := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [szegoExponentInfinity,norm_div,norm_neg,hc,div_le_iff₀ (by positivity : 0 < 2*Real.pi)]
  convert hbd' using 1
  unfold szegoInfinityExponentCap
  ring

open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoPhysicalTube

theorem szegoInfinity_norm_and_inv_norm_le_of_local_data
    {a b Xr L η B G : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' g U V W) :
    ‖szegoInfinity a b χ χ' g‖ ≤ Real.exp (szegoInfinityExponentCap G L) ∧
    ‖(szegoInfinity a b χ χ' g)⁻¹‖ ≤ Real.exp (szegoInfinityExponentCap G L) :=
  norm_exp_and_inverse_le (szegoExponentInfinity_bound_of_local_data D).2

def physicalLensJumpPrefactor (δ Kmax L m : ℝ) : ℝ :=
  lensJumpPrefactor (Real.exp (szegoInfinityExponentCap (physicalSzegoValueCap δ Kmax) L))
    (Real.exp (physicalSzegoExponentCap δ Kmax L))
    (Real.exp (physicalSzegoValueCap δ Kmax)) m (2*Kmax+1)

/-- The jump built from the true scalar Szegő factor and the physical
full Mellin prefactor (its exponential identity is in B42). -/
def physicalOuterLensDelta (a b d q : ℝ) (χ χ' : ℝ → ℝ) (w φ : ℂ) : Mat2 :=
  outerLensDelta (szegoInfinity a b χ χ' (weightLog d)) (curvedGamma a b χ w)
    (szegoFunction a b χ χ' (weightLog d) w) (Complex.exp (weightLog d w)) φ q

theorem physicalLensJumpPrefactor_nonneg (δ Kmax L m : ℝ) :
    0 ≤ physicalLensJumpPrefactor δ Kmax L m := by
  unfold physicalLensJumpPrefactor lensJumpPrefactor
  positivity

/-- Feed the B42 scalar bounds directly, without choosing its hidden
physical-cut certificate a second time. No estimate for the actual
lens contours is inferred from this pointwise implication. -/
theorem physicalOuterLensDelta_norm_le_of_scalar_caps
    {a b Xr L δ Kmax d ρ q aL m : ℝ} {χ χ' : ℝ → ℝ} {w φ : ℂ} {U : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ χ' (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hq : 0 ≤ q) (hρ : 0 < ρ) (hm : 0 < m) (hR : 0 < 2*Kmax+1)
    (hw : w ∈ U)
    (hd : ‖szegoFunction a b χ χ' (weightLog d) w‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L))
    (hdi : ‖(szegoFunction a b χ χ' (weightLog d) w)⁻¹‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L))
    (hAlo : m*ρ ≤ ‖w-cartPoint a b‖) (hBlo : m*ρ ≤ ‖w-cartPoint a (-b)‖)
    (hAhi : ‖w-cartPoint a b‖ ≤ 2*Kmax+1) (hBhi : ‖w-cartPoint a (-b)‖ ≤ 2*Kmax+1)
    (hφ : aL*ρ^(3/2:ℝ) ≤ φ.re) :
    ‖physicalOuterLensDelta a b d q χ χ' w φ‖ ≤
      (physicalLensJumpPrefactor δ Kmax L m/Real.sqrt ρ)*
        Real.exp (-(q*aL*ρ^(3/2:ℝ))) := by
  obtain ⟨hi,hii⟩ := szegoInfinity_norm_and_inv_norm_le_of_local_data D
  have hf := (norm_exp_and_inverse_le (D.value_bound w hw)).2
  exact outerLensDelta_norm_le hq hm hR hρ hAlo hBlo hAhi hBhi
    hi hii hd hdi hf hφ

/-- Both exterior lens edges can instantiate the same scalar BL in D9.
The construction of those edges must supply their membership in the
physical tube, the two lower endpoint distances and their phase damping.
Neither a disk-boundary jump nor a ray jump is involved. -/
theorem physicalOuterLensDelta_norm_le_on_tube
    {a b Xr L δ Kmax d ρ M P q aL m : ℝ} {χ χ' : ℝ → ℝ} {w φ : ℂ}
    (H : PhysicalCutTubeClearance a δ Kmax d ρ M P (curvedCut b χ))
    (D : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ χ' (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hL : 0 ≤ L) (hq : 0 ≤ q) (hρ : 0 < ρ) (hm : 0 < m)
    (hw : w ∈ physicalCutTube (curvedCut b χ) (M*ρ)) (hoff : w ∉ curvedCut b χ)
    (hAlo : m*ρ ≤ ‖w-cartPoint a b‖) (hBlo : m*ρ ≤ ‖w-cartPoint a (-b)‖)
    (hφ : aL*ρ^(3/2:ℝ) ≤ φ.re) :
    ‖physicalOuterLensDelta a b d q χ χ' w φ‖ ≤
      (physicalLensJumpPrefactor δ Kmax L m/Real.sqrt ρ)*
        Real.exp (-(q*aL*ρ^(3/2:ℝ))) := by
  have hb : -b ≤ b := by linarith only [D.graph.height_pos]
  have hA : cartPoint a b ∈ curvedCut b χ := by
    have H' := outer_arc_mem_cut (χ:=χ) (show b ∈ Icc (-b) b from ⟨hb,le_rfl⟩)
    rwa [D.graph.right_end] at H'
  have hB : cartPoint a (-b) ∈ curvedCut b χ := by
    have H' := outer_arc_mem_cut (χ:=χ) (show -b ∈ Icc (-b) b from ⟨le_rfl,hb⟩)
    rwa [D.graph.left_end] at H'
  have hR : 0 < 2*Kmax+1 := by
    have hKmax := (norm_nonneg _).trans (H.cut_geometry.pointwise _ hA).2.2
    positivity
  have hwu := (H.tube_pointwise w hw).2.2
  have hdist {s : ℂ} (hs : s ∈ curvedCut b χ) : ‖w-s‖ ≤ 2*Kmax+1 :=
    (norm_sub_le _ _).trans (by linarith only [hwu,(H.cut_geometry.pointwise s hs).2.2])
  obtain ⟨hd,hdi⟩ := szegoFunction_norm_and_inv_norm_le_in_tube H D hL hw hoff
  exact physicalOuterLensDelta_norm_le_of_scalar_caps D hq hρ hm hR hw hd hdi
    hAlo hBlo (hdist hA) (hdist hB) hφ

end
end Nuttall.DeficitI.OuterPhysicalPrefactor
