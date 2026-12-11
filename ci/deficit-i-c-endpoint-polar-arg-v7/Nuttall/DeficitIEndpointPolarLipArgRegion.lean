import Nuttall.DeficitIEndpointConformalLipBankLabels
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The conformal normal test equals the literal angular bank
of the opened lip in its model plane. The angular difference
is principal near each regular lip; no principal argument is
differentiated at the negative-axis cut. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

noncomputable section

set_option autoImplicit false

private theorem polarGap_eq_im (Θ : ℝ→ℝ) (r : ℝ) (z : ℂ) :
    rotatedPolarLipGap Θ r z =
       (Complex.exp (((-(Θ (‖z‖^2)-Θ (r^2)):ℝ):ℂ)*Complex.I)*z).im := by
  unfold rotatedPolarLipGap
  simp only [mul_zero,Complex.zero_im,zero_add,Complex.exp_ofReal_mul_I,
    Real.cos_neg,Real.sin_neg,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im]
  ring

/-- Exact unrotated formula for the same polar sign test. It
is usable with the chart coordinates of every regular native
radial/turn point. -/
theorem rotatedPolarLipGap_eq_norm_mul_sin_arg_sub
    (Θ : ℝ→ℝ) (r : ℝ) (z : ℂ) :
    let ω := Complex.exp (((-Θ (r^2):ℝ):ℂ)*Complex.I)
    rotatedPolarLipGap Θ r (ω*z) =
      ‖z‖*Real.sin (z.arg-Θ (‖z‖^2)) := by
  intro ω
  have hn : ‖ω*z‖=‖z‖ := by
    rw [norm_mul,show ω=Complex.exp (((-Θ (r^2):ℝ):ℂ)*Complex.I) from rfl,
      Complex.norm_exp_ofReal_mul_I,one_mul]
  rw [polarGap_eq_im,hn]
  have hE :
      Complex.exp (((-(Θ (‖z‖^2)-Θ (r^2)):ℝ):ℂ)*Complex.I)*(ω*z) =
        Complex.exp (((-Θ (‖z‖^2):ℝ):ℂ)*Complex.I)*z := by
    rw [← mul_assoc,show ω=Complex.exp (((-Θ (r^2):ℝ):ℂ)*Complex.I) from rfl,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hE]
  simp only [Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,Complex.add_re,
    Complex.mul_re,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.I_re,Complex.I_im,Real.sin_sub]
  rw [mul_sub]
  calc
    _ = (‖z‖*Real.sin z.arg)*Real.cos (Θ (‖z‖^2)) -
        (‖z‖*Real.cos z.arg)*Real.sin (Θ (‖z‖^2)) := by
      rw [Complex.norm_mul_sin_arg,Complex.norm_mul_cos_arg]
      ring
    _ = _ := by ring

/-- Actual local angle comparison at fixed model radius. The
selected sector faces the negative axis; sign convention
agrees with the native physical upward labels. -/
def endpointArgLipRegion (tipUpper right : Bool) (Θ : ℝ→ℝ) (z : ℂ) : Option Bool :=
  if (if endpointLensUpper tipUpper right then Θ (‖z‖^2)<z.arg
      else z.arg<Θ (‖z‖^2)) then some (!right) else none

theorem endpointArgLipRegion_eq_gap
    (tipUpper right : Bool) (Θ : ℝ→ℝ) (r : ℝ) (z : ℂ)
    (hz : z≠0) (hδ : z.arg-Θ (‖z‖^2)∈Ioo (-Real.pi) Real.pi) :
    endpointArgLipRegion tipUpper right Θ z =
      endpointPolarLipRegion tipUpper right
        (rotatedPolarLipGap Θ r (Complex.exp (((-Θ (r^2):ℝ):ℂ)*Complex.I)*z)) := by
  rw [rotatedPolarLipGap_eq_norm_mul_sin_arg_sub]
  let δ := z.arg-Θ (‖z‖^2)
  have hp := norm_pos_iff.mpr hz
  have hP : (0<δ) ↔ (0<‖z‖*Real.sin δ) := by
    constructor
    · intro h
      exact mul_pos hp (Real.sin_pos_of_pos_of_lt_pi h hδ.2)
    · intro h
      by_contra! h'
      rcases lt_or_eq_of_le h' with hn|hn
      · have H := mul_neg_of_pos_of_neg hp (Real.sin_neg_of_neg_of_neg_pi_lt hn hδ.1)
        exact (not_lt_of_ge H.le) h
      · simpa [hn] using h
  have hN : (δ<0) ↔ (‖z‖*Real.sin δ<0) := by
    constructor
    · intro h
      exact mul_neg_of_pos_of_neg hp (Real.sin_neg_of_neg_of_neg_pi_lt h hδ.1)
    · intro h
      by_contra! h'
      rcases lt_or_eq_of_le h' with hn|hn
      · have H := mul_pos hp (Real.sin_pos_of_pos_of_lt_pi hn hδ.2)
        exact (not_lt_of_ge H.le) h
      · simpa [← hn] using h
  have E₁ : (Θ (‖z‖^2)<z.arg) ↔ 0<δ := sub_pos.symm
  have E₂ : (z.arg<Θ (‖z‖^2)) ↔ δ<0 := sub_neg.symm
  dsimp only [δ] at E₁ E₂ hP hN
  by_cases hs : endpointLensUpper tipUpper right = true
  · simp only [endpointArgLipRegion,endpointPolarLipRegion, hs, if_true, E₁,hP]
  · simp only [endpointArgLipRegion,endpointPolarLipRegion,if_neg hs,E₂,hN]

/-- Near an actual non-cut bank point, the rotated gap and the
principal angular selector agree throughout its neighborhood,
using the same radial angle profile. -/
theorem endpointArgLipRegion_eventually_eq_gap
    (tipUpper right : Bool) (Θ : ℝ→ℝ) (r : ℝ) (z₀ : ℂ)
    (hCut : z₀∈Complex.slitPlane)
    (hΘ : ContinuousAt Θ (‖z₀‖^2))
    (hArg : z₀.arg=Θ (‖z₀‖^2)) :
    (fun z => endpointArgLipRegion tipUpper right Θ z) =ᶠ[𝓝 z₀]
      (fun z => endpointPolarLipRegion tipUpper right
        (rotatedPolarLipGap Θ r (Complex.exp (((-Θ (r^2):ℝ):ℂ)*Complex.I)*z))) := by
  have hN : Tendsto (fun z : ℂ => ‖z‖^2) (𝓝 z₀) (𝓝 (‖z₀‖^2)) :=
    (continuous_norm.pow 2).continuousAt.tendsto
  have hd : Tendsto (fun z : ℂ => z.arg-Θ (‖z‖^2)) (𝓝 z₀) (𝓝 0) := by
    have H := (Complex.continuousAt_arg hCut).tendsto.sub (hΘ.tendsto.comp hN)
    simpa only [Function.comp_apply,hArg,sub_self] using H
  have hSmall : ∀ᶠ z in 𝓝 z₀, z.arg-Θ (‖z‖^2)∈Ioo (-Real.pi) Real.pi :=
    hd.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  have hNz : ∀ᶠ z : ℂ in 𝓝 z₀, z≠0 :=
    isOpen_compl_singleton.mem_nhds (Complex.slitPlane_ne_zero hCut)
  filter_upwards [hSmall,hNz] with z hz h0
  exact endpointArgLipRegion_eq_gap tipUpper right Θ r z h0 hz

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.rotatedPolarLipGap_eq_norm_mul_sin_arg_sub
#print axioms Nuttall.DeficitI.endpointArgLipRegion_eq_gap
#print axioms Nuttall.DeficitI.endpointArgLipRegion_eventually_eq_gap
