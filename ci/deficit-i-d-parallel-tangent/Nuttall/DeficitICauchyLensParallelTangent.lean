import Nuttall.DeficitICauchyLensTurnParallelJoin
import Mathlib.Tactic.Abel

/-!
The actual physical parallel tangent is the negative normalization
of the first inverse-chart derivative. Its Lipschitz and small-turn
constants do not depend on the small circle radius.
-/

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

theorem d8CurveUnitTangent_sub_norm_le {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖cauchyCurveUnitTangent z - cauchyCurveUnitTangent w‖ ≤ 2 * ‖z-w‖ / ‖w‖ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have he :
      cauchyCurveUnitTangent z - cauchyCurveUnitTangent w =
        (‖w‖⁻¹ : ℝ) • (z-w) + ((‖z‖⁻¹ - ‖w‖⁻¹ : ℝ)) • z := by
    simp only [cauchyCurveUnitTangent, smul_sub, sub_smul]
    abel
  have hscalar : (‖z‖⁻¹ - ‖w‖⁻¹) * ‖z‖ = (‖w‖ - ‖z‖) / ‖w‖ := by
    field_simp [hzn.ne', hwn.ne'] <;> ring
  have hnorm :
      ‖((‖z‖⁻¹ - ‖w‖⁻¹ : ℝ)) • z‖ = |‖w‖ - ‖z‖| / ‖w‖ := calc
    _ = |(‖z‖⁻¹ - ‖w‖⁻¹ : ℝ)| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = |(‖z‖⁻¹ - ‖w‖⁻¹) * ‖z‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg z)]
    _ = _ := by rw [hscalar, abs_div, abs_of_pos hwn]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [hnorm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn)]
  calc
    _ ≤ ‖w‖⁻¹ * ‖z-w‖ + ‖z-w‖ / ‖w‖ := by
      refine add_le_add (le_refl _) (div_le_div_of_nonneg_right ?_ hwn.le)
      simpa only [norm_sub_rev w z] using abs_norm_sub_norm_le w z
    _ = _ := by ring

private theorem d8CurveUnitTangent_smul_of_neg {a : ℝ} (ha : a < 0) (z : ℂ) :
    cauchyCurveUnitTangent (a • z) = -cauchyCurveUnitTangent z := by
  unfold cauchyCurveUnitTangent
  rw [norm_smul, Real.norm_eq_abs, abs_of_neg ha, mul_inv_rev, smul_smul]
  have h : (‖z‖⁻¹ * (-a)⁻¹) * a = -(‖z‖⁻¹) := by
    rw [mul_assoc, inv_neg, neg_mul, inv_mul_cancel₀ ha.ne, mul_neg, mul_one]
  rw [h, neg_smul]

/-- Explicit Lipschitz constant in the true arclength. -/
def d8LensParallelTangentLip (dlo dhi K : ℝ) : ℝ :=
  (2 * (K/((8/9 : ℝ)*dlo)^3) * ((10/9 : ℝ)*dhi)) / ((7/8 : ℝ)*dhi⁻¹)

/-- The two ingredients are separate: relativeFirst controls the global
turn, and the second derivative bound controls changes on short scales. -/
theorem PhysicalEndpointInverseCertificate.parallel_normalized_first_pair
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (hhi : 0 < dhi) (hS : 0 ≤ S)
    {p q : ℂ} (hp : p ∈ closedBall (0 : ℂ) S) (hq : q ∈ closedBall (0 : ℂ) S) :
    ‖cauchyCurveUnitTangent (D.Z₁ q) - cauchyCurveUnitTangent (D.Z₁ p)‖ ≤
      min (1/2) (d8LensParallelTangentLip dlo dhi K * ‖D.Z q-D.Z p‖) := by
  let B₂ := K/((8/9 : ℝ)*dlo)^3
  let m := (7/8 : ℝ)*dhi⁻¹
  let U := (10/9 : ℝ)*dhi
  have hm : 0 < m := by dsimp [m]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hpn : m ≤ ‖D.Z₁ p‖ := D.first_norm_ge_of_mem_closedBall hp
  have hqn : m ≤ ‖D.Z₁ q‖ := D.first_norm_ge_of_mem_closedBall hq
  have hpn' : D.Z₁ p ≠ 0 := norm_pos_iff.mp (hm.trans_le hpn)
  have hqn' : D.Z₁ q ≠ 0 := norm_pos_iff.mp (hm.trans_le hqn)
  have h0 : 0 < ‖D.Z₁ 0‖ := (inv_pos.mpr hhi).trans_le D.centerSpeedLower
  have hcenter (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) S) (hzn : D.Z₁ z ≠ 0) :
      ‖cauchyCurveUnitTangent (D.Z₁ z) -
          cauchyCurveUnitTangent (D.Z₁ 0)‖ ≤ 1/4 := by
    refine (d8CurveUnitTangent_sub_norm_le hzn (norm_pos_iff.mp h0)).trans ?_
    calc
      _ ≤ (2*(‖D.Z₁ 0‖/8))/‖D.Z₁ 0‖ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (D.relativeFirst z hz) (by norm_num)) h0.le
      _ = _ := by field_simp [h0.ne'] <;> ring
  refine le_min ?_ ?_
  · have hsplit :
        cauchyCurveUnitTangent (D.Z₁ q) - cauchyCurveUnitTangent (D.Z₁ p) =
          (cauchyCurveUnitTangent (D.Z₁ q) - cauchyCurveUnitTangent (D.Z₁ 0)) +
          (cauchyCurveUnitTangent (D.Z₁ 0) - cauchyCurveUnitTangent (D.Z₁ p)) := by abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith only [hcenter q hq hqn',
      (show ‖cauchyCurveUnitTangent (D.Z₁ 0) - cauchyCurveUnitTangent (D.Z₁ p)‖ ≤ 1/4 by
        rw [norm_sub_rev]
        exact hcenter p hp hpn')]
  · have hZ : ‖D.Z₁ q-D.Z₁ p‖ ≤ B₂ * ‖q-p‖ :=
      (convex_closedBall (0 : ℂ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz => (D.second z hz).1.hasDerivWithinAt) D.secondBound hp hq
    have hB₂ : 0 ≤ B₂ := (norm_nonneg _).trans (D.secondBound p hp)
    have hQ : ‖q-p‖ ≤ U * ‖D.Z q-D.Z p‖ := by
      simpa only [mul_comm] using (div_le_iff₀ hU).1 (D.distortion p hp q hq).1
    have hBQ : ‖D.Z₁ q-D.Z₁ p‖ ≤ B₂*(U*‖D.Z q-D.Z p‖) :=
      hZ.trans (mul_le_mul_of_nonneg_left hQ hB₂)
    calc
      _ ≤ 2*‖D.Z₁ q-D.Z₁ p‖/‖D.Z₁ p‖ := d8CurveUnitTangent_sub_norm_le hqn' hpn'
      _ ≤ 2*‖D.Z₁ q-D.Z₁ p‖/m := div_le_div_of_nonneg_left (by positivity) hm hpn
      _ ≤ (2*(B₂*(U*‖D.Z q-D.Z p‖)))/m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBQ (by norm_num)) hm.le
      _ = _ := by unfold d8LensParallelTangentLip; dsimp [B₂, U, m]; ring

/-- Both simultaneous tangent bounds in the original physical
arclength and orientation, including the exact left seam. -/
theorem PhysicalEndpointInverseCertificate.lensParallel_tangent_pair
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ E : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hE : 2*(C₁*ρ) ≤ E) (hES : E < S) :
    let d := C₁ * ρ
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let L := cauchyCurveArclength w (2*d) E
    let γ := cauchyCurveArclengthParam ψ w (2*d) (d/2) S
    let v := cauchyCurveArclengthTangent w (2*d) (d/2) S
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      ‖v t-v s‖ ≤ min (1/2) (d8LensParallelTangentLip dlo dhi K * |t-s|) := by
  intro d ψ w L γ v s hs t ht
  have P := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  have hd : 0 < d := mul_pos hC hρ
  have hS : 0 < S := (by positivity : 0 < 2*d).trans (hE.trans_lt hES)
  have hm₂ : 2*(c₁*ρ) ≤ d := by
    simpa only [mul_assoc, d] using mul_le_mul_of_nonneg_right hsmall hρ.le
  have himage (x : ℝ) (hx : x ∈ Icc 0 L) :
      ∃ q ∈ closedBall (0 : ℂ) S,
        γ x = D.Z q ∧ v x = -cauchyCurveUnitTangent (D.Z₁ q) := by
    let i := cauchyCurveArclengthInv w (2*d) (d/2) S x
    let q := lensHorizontal (c₁*ρ) side i
    let α := -i / Real.sqrt (i^2 - (c₁*ρ)^2)
    have hi : i ∈ Icc (2*d) E := P.inverse_mem hx
    have hi₀ : 0 < i := by linarith only [hd, hi.1]
    have hmi : c₁*ρ < i := by linarith only [hm₂, hd, hi.1]
    have hrad : 0 < i^2-(c₁*ρ)^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hmi) (show 0 < i+c₁*ρ by positivity)]
    have hα : α < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hi₀) (Real.sqrt_pos.mpr hrad)
    obtain ⟨he, heD, _⟩ := d8LensTurn_parallel_modelJet_of_ge side hρ hc hC hsmall hi.1
    have hqN : ‖q‖ = i := by
      change ‖lensHorizontal (c₁*ρ) side i‖ = i
      rw [← he]
      exact lensPoint_norm i side _ hi₀.le
    have hq : q ∈ closedBall (0 : ℂ) S := by
      simpa only [Metric.mem_closedBall, dist_zero_right, hqN] using hi.2.trans hES.le
    have hvel : w i = α • D.Z₁ q := by
      change d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side i = _
      rw [d8PhysicalLensTurnD, he, heD, lensHorizontalD, Complex.real_smul]
      exact mul_comm _ _
    refine ⟨q, hq, ?_, ?_⟩
    · change D.Z (lensTransition ρ c₁ C₁ side i) = D.Z q
      exact congrArg D.Z he
    · change cauchyCurveUnitTangent (w i) = _
      rw [hvel]
      exact d8CurveUnitTangent_smul_of_neg hα _
  obtain ⟨p, hp, hγs, hvs⟩ := himage s hs
  obtain ⟨q, hq, hγt, hvt⟩ := himage t ht
  have hD := P.arclengthParam.toFiniteArcData
  have hdist : ‖γ t-γ s‖ ≤ |t-s| := by
    simpa only [Real.norm_eq_abs, one_mul] using
      (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (hD.tangent x hx).hasDerivWithinAt)
        (fun x hx => (hD.tangent_unit x hx).le) hs ht
  have hΛ : 0 ≤ d8LensParallelTangentLip dlo dhi K := by
    have hB₂ : 0 ≤ K/((8/9 : ℝ)*dlo)^3 :=
      (norm_nonneg _).trans (D.secondBound p hp)
    unfold d8LensParallelTangentLip
    positivity
  have hpq := D.parallel_normalized_first_pair hdhi hS.le hp hq
  have hvnorm :
      ‖v t-v s‖ = ‖cauchyCurveUnitTangent (D.Z₁ q)-cauchyCurveUnitTangent (D.Z₁ p)‖ := by
    rw [hvt, hvs, neg_sub_neg, norm_sub_rev]
  rw [hvnorm]
  refine hpq.trans (min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ hΛ))
  simpa only [← hγt, ← hγs] using hdist

end
end Nuttall.DeficitI
