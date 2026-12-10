import Nuttall.DeficitIOuterLog
import Nuttall.DeficitIPhysicalPhaseExteriorRay
import Nuttall.DeficitIJumpAlgebra
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative damping on the unbounded vertical arms. This is a
jump-density estimate, not the far field of its Cauchy transform. -/
namespace Nuttall.DeficitI.PhysicalVerticalJumpBound

open Set MeasureTheory Filter
open scoped ENNReal

noncomputable section

def verticalDampingEnvelope (k ρ B : ℝ) : ℝ :=
  6*Real.exp 2*B*Real.exp (-k*ρ^(3/2:ℝ)/2)

/-- A polynomial of degree two is absorbed without losing the linear
tail in the true rate min(t^(3/2),t), with k=c q ε. -/
theorem vertical_polynomial_damping_le {k ρ B t : ℝ}
    (hk : 4 ≤ k) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (ht : ρ ≤ t) (hB : 0 ≤ B) :
    B*(1+t)^2 * Real.exp (-k*min (t^(3/2:ℝ)) t) ≤
      verticalDampingEnvelope k ρ B * Real.exp (-t) := by
  have ht₀ := hρ₀.trans ht
  have hp0 : 0 ≤ ρ^(3/2:ℝ) := Real.rpow_nonneg hρ₀ _
  have hp : ρ^(3/2:ℝ) ≤ ρ := by
    rcases hρ₀.eq_or_lt with h | h
    · simp [← h]
    · simpa using Real.rpow_le_rpow_of_exponent_ge h hρ₁ (by norm_num : (1:ℝ)≤3/2)
  have hc : ρ^(3/2:ℝ) ≤ min (t^(3/2:ℝ)) t :=
    le_min (Real.rpow_le_rpow hρ₀ ht (by norm_num)) (hp.trans ht)
  have hpoly : (1+t)^2 ≤ 6*Real.exp t := by
    have H := Real.pow_div_factorial_le_exp t ht₀ 2
    norm_num at H
    nlinarith only [H,Real.one_le_exp ht₀,sq_nonneg (t-1)]
  have he : t-k*min (t^(3/2:ℝ)) t ≤ 2-k*ρ^(3/2:ℝ)/2-t := by
    by_cases h : t ≤ 1
    · have hK := mul_le_mul_of_nonneg_left hc (by linarith only [hk] : 0 ≤ k)
      have hP := mul_nonneg (by linarith only [hk] : 0 ≤ k) hp0
      nlinarith only [h,hK,hP]
    · have h₁ : 1 ≤ t := (lt_of_not_ge h).le
      have hpower : t ≤ t^(3/2:ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ)≤3/2)
      rw [min_eq_right hpower]
      have hT := mul_nonneg (by linarith only [hk] : 0 ≤ k/2-2) ht₀
      have hJ := mul_le_mul_of_nonneg_left hc (by linarith only [hk] : 0 ≤ k/2)
      rw [min_eq_right hpower] at hJ
      nlinarith only [hT,hJ]
  calc
    _ ≤ (B*(6*Real.exp t))*Real.exp (-k*min (t^(3/2:ℝ)) t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hB) (Real.exp_pos _).le
    _ = (6*B)*Real.exp (t-k*min (t^(3/2:ℝ)) t) := by
      rw [sub_eq_add_neg,Real.exp_add]
      ring_nf
    _ ≤ (6*B)*Real.exp (2-k*ρ^(3/2:ℝ)/2-t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = _ := by
      conv_lhs => arg 2; rw [show 2-k*ρ^(3/2:ℝ)/2-t = 2+(-k*ρ^(3/2:ℝ)/2)+(-t) by ring_nf]
      rw [Real.exp_add,Real.exp_add]
      unfold verticalDampingEnvelope
      ring_nf

set_option maxHeartbeats 600000 in
/-- This records the actual essential supremum and square integral
consequences on one real half-line. The second estimate is stronger
than just asserting L² for fixed parameters. -/
theorem vertical_exp_envelope_Linfty_L2 {E : Type*} [NormedAddCommGroup E]
    {j : ℝ → E} {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (hj : AEStronglyMeasurable j (volume.restrict (Ioi ρ)))
    (hb : ∀ t ∈ Ioi ρ, ‖j t‖ ≤ A*Real.exp (-t)) :
    MemLp j ∞ (volume.restrict (Ioi ρ)) ∧
    (∀ t ∈ Ioi ρ, ‖j t‖ ≤ A) ∧
    MemLp j 2 (volume.restrict (Ioi ρ)) ∧
    (∫ t in Ioi ρ, ‖j t‖^2) ≤ A^2/2 := by
  let μ : Measure ℝ := volume.restrict (Ioi ρ)
  have hsup (t : ℝ) (ht : t ∈ Ioi ρ) : ‖j t‖ ≤ A := by
    have ht' : 0 ≤ t := hρ.trans (le_of_lt (mem_Ioi.mp ht))
    exact (hb t ht).trans (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht')))
  have hmax : ∀ᵐ t ∂μ, ‖j t‖ ≤ A := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := ρ))] with t ht
    exact hsup t ht
  have hm : Integrable (fun t : ℝ => A^2*Real.exp ((-2)*t)) μ :=
    (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) ρ).const_mul _
  have hsq : ∀ᵐ t ∂μ, ‖j t‖^2 ≤ A^2*Real.exp ((-2)*t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := ρ))] with t ht
    have h : ‖j t‖^2 ≤ (A*Real.exp (-t))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2
    have Hval : (A*Real.exp (-t))^2 = A^2*Real.exp ((-2)*t) := by
      rw [mul_pow,pow_two (Real.exp (-t)),← Real.exp_add,show -t+-t=(-2)*t by ring_nf]
    exact h.trans_eq Hval
  have hi : Integrable (fun t => ‖j t‖^2) μ := hm.mono'
    (hj.norm.pow 2) (by
      filter_upwards [hsq] with t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact ht)
  have hLp : MemLp j 2 μ := (memLp_two_iff_integrable_sq_norm hj).mpr hi
  refine ⟨memLp_top_of_bound hj A hmax,hsup,hLp,?_⟩
  refine (integral_mono_ae hi hm hsq).trans ?_
  change (∫ t in Ioi ρ, A^2*Real.exp ((-2)*t)) ≤ A^2/2
  rw [MeasureTheory.integral_const_mul,integral_exp_mul_Ioi (a := -2) (by norm_num)]
  have hE : Real.exp ((-2)*ρ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hρ])
  nlinarith only [mul_le_mul_of_nonneg_left hE (sq_nonneg A)]

open Complex
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.OuterLog
open scoped Matrix Matrix.Norms.Operator

/-- B's exact three correction factors give a polynomial bound on the
full f, throughout the right Mellin half-plane and not just in a tube. -/
theorem physical_prefactor_polynomial {d : ℝ} {w : ℂ}
    (hd : 0 < d) (hw : 128 ≤ d*w.re) :
    ‖Complex.exp (weightLog d w)‖ ≤ 4*(1+‖w‖)^2 := by
  obtain ⟨_,hA,hZ,hG⟩ := physical_factor_data hd hw
  have H (z : ℂ) (hz : ‖z-1‖ ≤ 1/2) : ‖z‖ ≤ 3/2 := by
    have H' := norm_add_le (z-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at H'
    linarith only [H',hz]
  have hw₁ : 1 ≤ 1+‖w‖ := by linarith only [norm_nonneg w]
  have hPow : ‖w‖^(7/4:ℝ) ≤ (1+‖w‖)^2 := by
    calc
      _ ≤ (1+‖w‖)^(7/4:ℝ) := Real.rpow_le_rpow (norm_nonneg _) (by linarith only [hw₁])
        (by norm_num)
      _ ≤ (1+‖w‖)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hw₁ (by norm_num)
      _ = _ := by rw [Real.rpow_two]
  rw [exp_weightLog hd hw]
  simp only [norm_mul]
  rw [show (7/4:ℂ) = ((7/4:ℝ):ℂ) by norm_num,Complex.norm_cpow_real]
  calc
    _ ≤ (1+‖w‖)^2*(3/2)*(3/2)*(3/2) :=
      mul_le_mul
        (mul_le_mul (mul_le_mul hPow (H _ hA) (norm_nonneg _) (sq_nonneg _))
          (H _ hZ) (norm_nonneg _) (by positivity))
        (H _ hG) (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith only [sq_nonneg (1+‖w‖)]

/-- The physical outward parameter on either vertical arm is arclength. -/
theorem exteriorPhaseRayPoint_dist_between {a b σ t s : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    dist (exteriorPhaseRayPoint a b σ t) (exteriorPhaseRayPoint a b σ s) = |t-s| := by
  have H : exteriorPhaseRayPoint a b σ t-exteriorPhaseRayPoint a b σ s =
      ((σ*(t-s):ℝ):ℂ)*I := by unfold exteriorPhaseRayPoint; push_cast; ring
  have hσabs : |σ| = 1 := by rcases hσ with h|h <;> simp [h]
  rw [dist_eq_norm,H,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,hσabs,one_mul]

theorem physical_prefactor_polynomial_on_ray {a b d σ t : ℝ}
    (hd : 0 < d) (hda : 128 ≤ d*a) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hσ : σ = 1 ∨ σ = -1) :
    ‖Complex.exp (weightLog d (exteriorPhaseRayPoint a b σ t))‖ ≤
      (4*(1+a+b)^2)*(1+t)^2 := by
  let w := exteriorPhaseRayPoint a b σ t
  have hr : w.re = a := by simp [w,exteriorPhaseRayPoint,Complex.mul_re]
  have hσabs : |σ| = 1 := by rcases hσ with H|H <;> simp [H]
  have hn : ‖w‖ ≤ a+b+t := by
    unfold w exteriorPhaseRayPoint
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_mul,hσabs,one_mul,
      abs_of_nonneg (add_nonneg hb ht)]
    ring
  have H : 1+‖w‖ ≤ (1+a+b)*(1+t) := by
    nlinarith only [hn,mul_nonneg (add_nonneg ha hb) ht]
  refine (physical_prefactor_polynomial hd (hr.symm ▸ hda)).trans ?_
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖w‖) H 2
  calc
    _ ≤ 4*((1+a+b)*(1+t))^2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by ring

/-- z E₁₂: on the exterior vertical arms it is the upper entry,
not the E₂₁ from the lens. -/
def verticalNilpotent (z : ℂ) : Mat2 := !![0,z;0,0]

theorem verticalNilpotent_norm (z : ℂ) : ‖verticalNilpotent z‖ = ‖z‖ := by
  rw [Matrix.linfty_opNorm_def,Finset.univ_fin2,Finset.sup_insert,Finset.sup_singleton]
  simp only [Finset.sum_insert (by decide : (0:Fin 2) ∉ ({1}:Finset (Fin 2))),
    Finset.sum_singleton,NNReal.coe_max,NNReal.coe_add,coe_nnnorm]
  simp [verticalNilpotent,norm_nonneg]

theorem upper_sub_one_verticalNilpotent (z : ℂ) : upper z-1 = verticalNilpotent z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,verticalNilpotent,Matrix.one_fin_two]

/-- §7's actual vertical jump, conjugated by the supplied values of the
outer model and its inverse. The same coefficient and orientation are
used on the upper and lower arms. -/
def physicalVerticalDelta (N Ni : ℝ → Mat2) (a b u h R lam ε σ d q t : ℝ) : Mat2 :=
  let w := exteriorPhaseRayPoint a b σ t
  let φ := exteriorPhysicalPhase a b u h R lam ε σ w
  N t * verticalNilpotent (Complex.exp (weightLog d w)*Complex.exp ((q:ℂ)*φ)) * Ni t

theorem physicalVerticalDelta_eq_conjugated_jump_sub_one
    {N Ni : ℝ → Mat2} {a b u h R lam ε σ d q t : ℝ}
    (hN : N t * Ni t = 1) :
    let w := exteriorPhaseRayPoint a b σ t
    let φ := exteriorPhysicalPhase a b u h R lam ε σ w
    physicalVerticalDelta N Ni a b u h R lam ε σ d q t =
      N t * upper (Complex.exp (weightLog d w)*Complex.exp ((q:ℂ)*φ)) * Ni t-1 := by
  intro w φ
  change N t * verticalNilpotent (Complex.exp (weightLog d w)*Complex.exp ((q:ℂ)*φ)) * Ni t = _
  rw [← upper_sub_one_verticalNilpotent,mul_sub,mul_one,sub_mul,hN]

def physicalVerticalPolynomialCap (P a b ρ : ℝ) : ℝ :=
  (P/Real.sqrt ρ)*(4*(1+a+b)^2)

/-- The only model input is its actual product of maximum row-sum
norms on the vertical arm. The matrix density itself, exact Mellin
factor, both signs, true q ε and the integrable linear tail are all
part of the conclusion. -/
theorem physicalVerticalDelta_Linfty_L2_of_model_caps
    {N Ni : ℝ → Mat2} {a b u h R lam ε σ d q ρ P u₀ U b₀ B : ℝ}
    (hu₀ : 0 < u₀) (hu : u₀ ≤ u) (hh : 0 ≤ h) (hR : 0 < R)
    (he : 0 ≤ ε) (ha₀ : 0 ≤ a) (hσ : σ = 1 ∨ σ = -1)
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hB : b ≤ B) (hU : u+h+a ≤ U)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hs : R = u+h)
    (hl : lam = h*(2/R+ε))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hq : 0 ≤ q) (hd : 0 < d) (hda : 128 ≤ d*a)
    (hk : 4 ≤ exteriorRayDecayCoeff u₀ U b₀ B*(q*ε))
    (hP : 0 ≤ P)
    (hN : ∀ t ∈ Ioi ρ, ‖N t‖*‖Ni t‖ ≤ P/Real.sqrt ρ)
    (hΔ : AEStronglyMeasurable (physicalVerticalDelta N Ni a b u h R lam ε σ d q)
      (volume.restrict (Ioi ρ))) :
    let k := exteriorRayDecayCoeff u₀ U b₀ B*(q*ε)
    let A := verticalDampingEnvelope k ρ (physicalVerticalPolynomialCap P a b ρ)
    let j := physicalVerticalDelta N Ni a b u h R lam ε σ d q
    (∀ t ∈ Ioi ρ, ‖j t‖ ≤ A*Real.exp (-t)) ∧
    MemLp j ∞ (volume.restrict (Ioi ρ)) ∧
    (∀ t ∈ Ioi ρ, ‖j t‖ ≤ A) ∧
    MemLp j 2 (volume.restrict (Ioi ρ)) ∧
    (∫ t in Ioi ρ, ‖j t‖^2) ≤ A^2/2 := by
  intro k A j
  let c := exteriorRayDecayCoeff u₀ U b₀ B
  have hBcap : 0 ≤ physicalVerticalPolynomialCap P a b ρ := by
    unfold physicalVerticalPolynomialCap
    positivity
  have hA : 0 ≤ A := by
    unfold A verticalDampingEnvelope
    positivity
  have hb' : 0 ≤ b := hb₀.le.trans hb
  have hpoint (t : ℝ) (ht : t ∈ Ioi ρ) : ‖j t‖ ≤ A*Real.exp (-t) := by
    have ht' : ρ ≤ t := (mem_Ioi.mp ht).le
    have ht₀ := hρ.le.trans ht'
    let w := exteriorPhaseRayPoint a b σ t
    let φ := exteriorPhysicalPhase a b u h R lam ε σ w
    let z := Complex.exp (weightLog d w)*Complex.exp ((q:ℂ)*φ)
    have hΦ : φ.re ≤ -c*ε*min (t^(3/2:ℝ)) t :=
      exteriorPhysicalPhase_decay hu₀ hu hh hR he ha₀ hσ hb₀ hb hB hU ha hb₂ hs hl ht₀
    have e : ‖Complex.exp ((q:ℂ)*φ)‖ ≤ Real.exp (-k*min (t^(3/2:ℝ)) t) := by
      rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left hΦ hq).trans_eq (by change q*(-c*ε*_) = -(c*(q*ε))*_; ring)
    have hf := physical_prefactor_polynomial_on_ray hd hda ha₀ hb' ht₀ hσ
    have hz : ‖z‖ ≤ (4*(1+a+b)^2)*(1+t)^2*Real.exp (-k*min (t^(3/2:ℝ)) t) := by
      unfold z
      rw [norm_mul]
      exact mul_le_mul hf e (norm_nonneg _) (by positivity)
    have Hcap : 0 ≤ P/Real.sqrt ρ := by positivity
    calc
      ‖j t‖ = ‖N t*verticalNilpotent z*Ni t‖ := rfl
      _ ≤ (‖N t‖*‖verticalNilpotent z‖)*‖Ni t‖ :=
        (Matrix.linfty_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
      _ = (‖N t‖*‖Ni t‖)*‖z‖ := by rw [verticalNilpotent_norm]; ring
      _ ≤ (P/Real.sqrt ρ)*((4*(1+a+b)^2)*(1+t)^2*Real.exp (-k*min (t^(3/2:ℝ)) t)) :=
        mul_le_mul (hN t ht) hz (norm_nonneg _) Hcap
      _ = physicalVerticalPolynomialCap P a b ρ*(1+t)^2*Real.exp (-k*min (t^(3/2:ℝ)) t) := by
        unfold physicalVerticalPolynomialCap
        ring
      _ ≤ _ := vertical_polynomial_damping_le hk hρ.le hρ₁ ht' hBcap
  exact ⟨hpoint,vertical_exp_envelope_Linfty_L2 hA hρ.le hΔ hpoint⟩

end
end Nuttall.DeficitI.PhysicalVerticalJumpBound
