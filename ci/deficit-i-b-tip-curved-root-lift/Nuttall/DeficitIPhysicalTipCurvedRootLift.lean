import Nuttall.DeficitICurvedRoot
import Nuttall.DeficitILowerEndpointGraph

/-! Recover the normalized local square-root lift from the *chosen*
curved root, not a principal square root chosen independently. The
algebra identifies the exact phase at that lift (with no real-part
projection) and transports the two explicit sign choices. -/
namespace Nuttall.DeficitI

open Complex
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.CurvedRoot
open scoped ComplexConjugate
noncomputable section

theorem physicalLocalPhase_eq_phaseWithRoot_at_lift
    {a u h R lam ε : ℝ} {A c B₀ v w : ℂ} (hv : v^2 = w-A) :
    physicalLocalPhase a u h R lam ε A c B₀ v =
      phaseWithRoot a u h R lam ε w (v*rootFactor c B₀ (w-A)) := by
  unfold physicalLocalPhase liftedG liftedSheet phaseWithRoot rootSheet
  have hW : A+v^2=w := by rw [hv]; ring
  rw [hW,hv]
  ring_nf

/-- The selected T itself determines v, so there is no ± ambiguity
in the exact phase identification. The negative lift remains available
as a separate equality. Conjugation here transports the selected sheet;
agreement with a globally reflected cut is a separate geometry step. -/
theorem physicalTip_curvedRoot_lift_exact
    {a b u h R lam ε : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b) (hu : 0 < u) (top : Bool)
    (hPlus : w ≠ cartPoint a b) (hMinus : w ≠ cartPoint a (-b)) :
    let σ : ℝ := if top then 1 else -1
    let A := endpointPoint a b σ
    let c := 2*(A-(a:ℂ))
    let B₀ := endpointFactor b σ
    let T := curvedRoot a b χ w
    let F := rootFactor c B₀ (w-A)
    let v := T/F
    F ≠ 0 ∧ v^2 = w-A ∧ v*F = T ∧
    physicalLocalPhase a u h R lam ε A c B₀ v = phaseWithRoot a u h R lam ε w T ∧
    physicalLocalPhase a u h R lam ε A c B₀ (-v) = -phaseWithRoot a u h R lam ε w T ∧
    (w.im ≠ 0 → phaseWithRoot a u h R lam ε (conj w) (conj T) =
      conj (physicalLocalPhase a u h R lam ε A c B₀ v)) := by
  intro σ A c B₀ T F v
  let B := cartPoint a (if top then -b else b)
  have hA : A = cartPoint a (if top then b else -b) := by
    cases top <;> apply Complex.ext <;> simp [A,σ,endpointPoint]
  have hOpp : A-c = B := by
    cases top <;> apply Complex.ext <;>
      simp [c,A,B,σ,endpointPoint,Complex.mul_re,Complex.mul_im] <;> ring
  have hc : c ≠ 0 := by
    intro he
    have H := congrArg Complex.im he
    cases top <;> simp [c,A,σ,endpointPoint,Complex.mul_im] at H <;> linarith
  have hB₀sq : B₀^2 = c := by
    cases top <;> apply Complex.ext <;>
      simp [A,c,B₀,σ,endpointFactor,endpointPoint,pow_two,Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [Real.sq_sqrt hb.le]
  have hB : w ≠ B := by
    cases top
    · simpa [B] using hPlus
    · simpa [B] using hMinus
  have hC : c+(w-A) = w-B := by rw [← hOpp]; ring
  have hC₀ : c+(w-A) ≠ 0 := by rw [hC]; exact sub_ne_zero.mpr hB
  have hξ : 1+(w-A)/c ≠ 0 := by
    intro he
    have he' : c*(1+(w-A)/c) = c+(w-A) := by field_simp [hc] <;> ring
    rw [he,mul_zero] at he'
    exact hC₀ he'.symm
  have hF₂ : F^2 = c+(w-A) := rootFactor_square hc hB₀sq hξ
  have hF : F ≠ 0 := by
    intro he
    apply hC₀
    rw [← hF₂,he]
    norm_num
  have hT₂ : T^2 = (w-A)*(w-B) := by
    have ht := curvedRoot_square (χ := χ) hPlus hMinus
    cases top
    · simpa [hA,B,mul_comm] using ht
    · simpa [hA,B] using ht
  have hvF : v*F = T := by
    change (T/F)*F = T
    exact div_mul_cancel₀ _ hF
  have hv : v^2 = w-A := by
    change (T/F)^2 = w-A
    rw [div_pow,hT₂,hF₂,hC]
    exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr hB)
  have hφ : physicalLocalPhase a u h R lam ε A c B₀ v =
      phaseWithRoot a u h R lam ε w T := by
    rw [physicalLocalPhase_eq_phaseWithRoot_at_lift hv]
    change phaseWithRoot a u h R lam ε w (v*F) = _
    rw [hvF]
  refine ⟨hF,hv,hvF,hφ,?_,?_⟩
  · rw [physicalLocalPhase_eq_phaseWithRoot_at_lift (by simpa only [neg_sq] using hv)]
    change phaseWithRoot a u h R lam ε w ((-v)*F) = _
    rw [neg_mul,hvF,phaseWithRoot_neg]
  intro hw
  have hI : (I*(b:ℂ))^2 = -(b:ℂ)^2 := by rw [mul_pow,Complex.I_sq] <;> ring
  have ht : T^2 = radicand a b w := by
    change curvedRoot a b χ w ^ 2 = _
    rw [curvedRoot_square (χ := χ) hPlus hMinus]
    calc
      _ = (w-(a:ℂ))^2 - (I*(b:ℂ))^2 := by
        unfold cartPoint
        push_cast
        ring
      _ = _ := by rw [hI]; unfold radicand; ring
  rw [hφ,phaseWithRoot_conj hu hb hw ht]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalLocalPhase_eq_phaseWithRoot_at_lift
#print axioms Nuttall.DeficitI.physicalTip_curvedRoot_lift_exact
