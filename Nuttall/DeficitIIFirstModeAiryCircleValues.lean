import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIAiryActualPairedCircleTrace
import Nuttall.DeficitIOuterReflection
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterWeight
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open scoped ComplexConjugate Matrix Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

private theorem arg_ne_pi_of_slit_B17
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z.arg ≠ Real.pi := by

  apply ne_of_lt
  apply Complex.arg_lt_pi_iff.mpr

  rcases Complex.mem_slitPlane_iff.mp hz with h | h

  · exact Or.inl h.le
  · exact Or.inr h

private theorem gammaRatio_conj_slit_B17
    {v : ℂ} (hv : v ∈ Complex.slitPlane) :
    gammaRatio (conj v) =
      conj (gammaRatio v) := by

  have he :
      (conj v+((5/4:ℝ):ℂ)-1/2)*
          Complex.log (conj v)-conj v =
      conj ((v+((5/4:ℝ):ℂ)-1/2)*
          Complex.log v-v) := by

    simp [Complex.log_conj _
      (arg_ne_pi_of_slit_B17 hv),
      Complex.conj_ofNat]

  unfold gammaRatio

  rw [he,Complex.exp_conj]

  simp [←Complex.Gamma_conj,
    Complex.conj_ofNat]

/-- Schwarz symmetry of the literal first-mode
    logarithm, on its actual signed domain. -/
theorem firstModeLog_conj_of_domain
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : w ∈ firstModeLogDomain d) :
    firstModeLog d (conj w) =
      conj (firstModeLog d w) := by

  change
    w ∈ Complex.slitPlane ∧
    ratFactor d w ∈ Complex.slitPlane ∧
    gammaFactor d w ∈ Complex.slitPlane
    at hw

  have hv : (d:ℂ)*w/4 ∈ Complex.slitPlane := by

    have H :=
      positive_scale_shift_slit
        (c := d/4) (r := 0)
        hw.1 (by positivity) le_rfl

    have he :
        (((d/4:ℝ):ℂ)*w+(0:ℝ)) =
          (d:ℂ)*w/4 := by
      push_cast <;> ring

    rwa [he] at H

  have Hr :
      ratFactor d (conj w) =
        conj (ratFactor d w) := by

    simp [ratFactor]

  have Hg :
      gammaFactor d (conj w) =
        conj (gammaFactor d w) := by

    have H :
        (d:ℂ)*(conj w)/4 =
          conj ((d:ℂ)*w/4) := by

      simp [Complex.conj_ofNat]

    simpa only [gammaFactor,H]
      using gammaRatio_conj_slit_B17 hv

  unfold firstModeLog

  rw [Hr,Hg,
    Complex.log_conj _
      (arg_ne_pi_of_slit_B17 hw.1),
    Complex.log_conj _
      (arg_ne_pi_of_slit_B17 hw.2.1),
    Complex.log_conj _
      (arg_ne_pi_of_slit_B17 hw.2.2)]

  simp [Complex.conj_ofNat]

private theorem firstMode_airytips_mem
    {a b Xr L : ℝ}
    {χ : ℝ → ℝ}
    (D : SzegoData a b Xr L 1
      χ (deriv χ) (fun z : ℂ => z) univ) :
    cartPoint a b ∈ curvedCut b χ ∧
    cartPoint a (-b) ∈ curvedCut b χ := by

  have hb : -b ≤ b :=
    by linarith only [D.height_pos]

  constructor

  · change
      (cartPoint a b).im ∈ Icc (-b) b ∧
        (cartPoint a b).re =
          χ (cartPoint a b).im

    rw [cartPoint_re,cartPoint_im,D.right_end]

    exact ⟨⟨hb,le_rfl⟩,rfl⟩

  · change
      (cartPoint a (-b)).im ∈ Icc (-b) b ∧
        (cartPoint a (-b)).re =
          χ (cartPoint a (-b)).im

    rw [cartPoint_re,cartPoint_im,D.left_end]

    exact ⟨⟨le_rfl,hb⟩,rfl⟩

/-- The actual lower outer unit is reflection
    of the upper one.

    Only geometric evenness of the same cut is
    required; reflection of the weight and
    Szego factor is derived. -/
theorem firstModeOuterUnit_reflection
    {a b Xr L η B G d r : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ} {w : ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hd : 0 < d)
    (hEven : ∀ y ∈ Icc (-b) b,
      χ (-y) = χ y)
    (hoff : w ∉ curvedCut b χ) :
    (↑(firstModeOuterUnit
      a b d χ (conj w)) : Mat) =
      d7Reflection false
        (↑(firstModeOuterUnit a b d χ w) : Mat) := by

  obtain ⟨hA,hB⟩ :=
    firstMode_airytips_mem HS.graph

  have hLog :
      ∀ y ∈ Ioo (-b) b,
        firstModeLog d
          (conj (cartPoint (χ y) y)) =
        conj (firstModeLog d
          (cartPoint (χ y) y)) := by

    intro y hy

    have hk : cartPoint (χ y) y ∈
        curvedCut b χ := by

      change
        (cartPoint (χ y) y).im ∈ Icc (-b) b ∧
          (cartPoint (χ y) y).re =
            χ (cartPoint (χ y) y).im

      rw [cartPoint_re,cartPoint_im]

      exact ⟨Ioo_subset_Icc_self hy,rfl⟩

    exact firstModeLog_conj_of_domain hd
      (HS.tube_subset (HS.cut_subset hk))

  have hwa : w ≠ cartPoint a b := by
    intro e
    apply hoff
    rwa [e]
  have hwb : w ≠ cartPoint a (-b) := by
    intro e
    apply hoff
    rwa [e]
  have H :=
    outerModel_at_conj
      HS.graph.height_pos
      hEven
      (fun y hy => (HS.graph.graph_value y hy).1)
      HS.graph.graph_deriv
      hLog
      hwa hwb

  change
    reflectedOuterModelData
      a b χ (deriv χ) (firstModeLog d) (conj w)
      =
    d7Reflection false
      (reflectedOuterModelData
        a b χ (deriv χ) (firstModeLog d) w)

  simpa [d7Reflection,d7ReflectionGauge,
    d7EntryConj] using H

/-- Fixed scalar exponent cap on either circle.
    Endpoint distances are at most 9 if b <= 3. -/
def firstModeCircleSzegoCap
    (η B G L : ℝ) : ℝ :=
  G/2+9*(max B (2*G/η)*(L+1)/2)

def firstModeCircleModelCap
    (η B G L : ℝ) : ℝ :=
  2*Real.exp (szegoInfinityExponentCap G L)*
    Real.exp (firstModeCircleSzegoCap η B G L)*
    Real.sqrt (Real.sqrt 9)

/-- Actual half-weight norms, without the
    full-theta logarithm. -/
theorem firstModeHalfWeightUnit_norms
    {d G : ℝ} {w : ℂ}
    (hG : ‖firstModeLog d w‖ ≤ G) :
    ‖(↑(firstModeHalfWeightUnit d w) : Mat)‖
      ≤ Real.exp (G/2) ∧
    ‖(↑(firstModeHalfWeightUnit d w)⁻¹ : Mat)‖
      ≤ Real.exp (G/2) := by

  have hHalf :
      ‖firstModeLog d w/2‖ ≤ G/2 := by

    rw [norm_div,
      show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]

    exact div_le_div_of_nonneg_right
      hG (by norm_num)

  obtain ⟨h,h'⟩ :=
    norm_exp_and_inverse_le hHalf

  constructor

  · change
      ‖d7Weight
        (Complex.exp (firstModeLog d w/2))‖ ≤ _

    rw [mat2_norm_eq_max_row_sum]

    simpa [d7Weight] using max_le h h'

  · change
      ‖d7WeightInverse
        (Complex.exp (firstModeLog d w/2))‖ ≤ _

    rw [mat2_norm_eq_max_row_sum]

    simpa [d7WeightInverse] using max_le h' h

/-- Derive every weight-dependent numerical
    field of D7CircleTrace from B14A.

    No norm of N, its inverse, Fhalf or f
    is accepted as an extra hypothesis. -/
theorem firstMode_circle_value_caps
    {a b Xr L η B G d r ρ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ} {w : ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hL : 0 ≤ L)
    (hb3 : b ≤ 3)
    (hρ : 0 < ρ)
    (hρb : ρ ≤ b)
    (hρr : ρ < r)
    (hw : ‖w-cartPoint a b‖ = ρ)
    (hoff : w ∉ curvedCut b χ) :
    let K := firstModeCircleModelCap η B G L
    let N := firstModeOuterUnit a b d χ w
    let Fhalf := firstModeHalfWeightUnit d w
    0 < K ∧
    ‖(N : Mat)‖ ≤ K/ρ^(1/4:ℝ) ∧
    ‖(↑N⁻¹ : Mat)‖ ≤ K/ρ^(1/4:ℝ) ∧
    ‖(Fhalf : Mat)‖ ≤ Real.exp (G/2) ∧
    ‖(↑Fhalf⁻¹ : Mat)‖ ≤ Real.exp (G/2) ∧
    ‖firstModePrefactor d w‖ ≤ Real.exp G := by

  intro K N Fhalf

  obtain ⟨hA,hB⟩ :=
    firstMode_airytips_mem HS.graph

  have hb : 0 < b := HS.graph.height_pos

  have hneA : w ≠ cartPoint a b :=
    fun e => hoff (e.symm ▸ hA)

  have hneB : w ≠ cartPoint a (-b) :=
    fun e => hoff (e.symm ▸ hB)

  have hwU :
      w ∈ physicalCutTube (curvedCut b χ) r := by

    change infDist w (curvedCut b χ) < r

    have H := infDist_le_dist_of_mem hA (x := w)

    rw [dist_eq_norm,hw] at H

    exact H.trans_lt hρr

  have hTipGap :
      ‖cartPoint a b-cartPoint a (-b)‖ =
        2*b :=
    endpoints_distance a b hb

  have hBlo : ρ ≤ ‖w-cartPoint a (-b)‖ := by

    have H :=
      norm_add_le
        (cartPoint a b-w)
        (w-cartPoint a (-b))

    rw [sub_add_sub_cancel,hTipGap,
      norm_sub_rev (cartPoint a b) w,hw] at H

    linarith only [H,hρb]

  have hAhi : ‖w-cartPoint a b‖ ≤ 9 := by
    rw [hw]
    linarith only [hρb,hb3]

  have hBhi : ‖w-cartPoint a (-b)‖ ≤ 9 := by

    have H :=
      norm_add_le
        (w-cartPoint a b)
        (cartPoint a b-cartPoint a (-b))

    rw [sub_add_sub_cancel,hw,hTipGap] at H

    linarith only [H,hρb,hb3]

  have hRootSq :
      ‖curvedRoot a b χ w‖^2 ≤ (9:ℝ)^2 := by

    rw [curvedRoot_norm_sq hneA hneB,pow_two]

    exact mul_le_mul hAhi hBhi
      (norm_nonneg _) (by norm_num)

  have hRoot : ‖curvedRoot a b χ w‖ ≤ 9 :=
    (sq_le_sq₀
      (norm_nonneg _) (by norm_num)).mp hRootSq

  have hMax : 0 ≤ max B (2*G/η) :=
    (div_nonneg
      (mul_nonneg (by norm_num) HS.value_nonneg)
      HS.radius_pos.le).trans (le_max_right _ _)

  have hCoef :
      0 ≤ max B (2*G/η)*(L+1)/2 :=
    by positivity

  have hE :
      ‖szegoExponent a b χ (deriv χ)
        (firstModeLog d) w‖ ≤
          firstModeCircleSzegoCap η B G L := by

    unfold firstModeCircleSzegoCap

    exact
      (HS.szegoExponent_norm_le hwU hoff).trans
        (add_le_add_right
          (mul_le_mul_of_nonneg_right
            hRoot hCoef) _)

  obtain ⟨hD,hDi⟩ :=
    norm_exp_and_inverse_le hE

  obtain ⟨hI,hIi⟩ :=
    szegoInfinity_norm_and_inv_norm_le_of_local_data
      HS

  obtain ⟨hγ,hγi⟩ :=
    curvedGamma_and_inv_le_of_tip_distances
      (χ := χ)
      (m := 1) (R := 9)
      (by norm_num) (by norm_num) hρ
      (by simpa only [one_mul] using hw.ge)
      (by simpa only [one_mul] using hBlo)
      hAhi hBhi

  have hN :=
    outerModel_norms_le hI hIi hD hDi hγ hγi

  have hPow :
      Real.sqrt (Real.sqrt ρ) =
        ρ^(1/4:ℝ) := by

    rw [Real.sqrt_eq_rpow (Real.sqrt ρ),
      Real.sqrt_eq_rpow ρ,
      ←Real.rpow_mul hρ.le]

    norm_num

  have hQuarter :
      quarterLensBound 1 9 ρ =
        Real.sqrt (Real.sqrt 9)/ρ^(1/4:ℝ) := by

    rw [quarterLensBound_eq_ratio
      (by norm_num : (0:ℝ)<1)
      (by norm_num : (0:ℝ)<9),
      div_one,hPow]

  have hK :
      2*Real.exp (szegoInfinityExponentCap G L)*
        Real.exp (firstModeCircleSzegoCap η B G L)*
        quarterLensBound 1 9 ρ =
          K/ρ^(1/4:ℝ) := by

    rw [hQuarter]

    simp only [K,firstModeCircleModelCap,
      mul_div_assoc]

  obtain ⟨hF,hFi⟩ :=
    firstModeHalfWeightUnit_norms
      (HS.value_bound w hwU)

  have hf :
      ‖firstModePrefactor d w‖ ≤ Real.exp G := by

    rw [←exp_firstModeLog (HS.tube_subset hwU)]

    exact
      (norm_exp_and_inverse_le
        (HS.value_bound w hwU)).1

  exact
    ⟨by
      unfold K firstModeCircleModelCap
      positivity,
     hN.1.trans_eq hK,
     hN.2.trans_eq hK,
     hF,hFi,hf⟩

end
end Nuttall.DeficitII
