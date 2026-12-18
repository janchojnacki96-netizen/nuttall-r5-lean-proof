import Nuttall.DeficitIIFirstModeLensForcing
import Nuttall.DeficitIIFirstModePhysicalNativeJumpFamily

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterPhysicalPrefactor
open scoped Matrix Matrix.Norms.Operator
open scoped BigOperators ENNReal

noncomputable section

set_option maxRecDepth 8192

/-- The finite physical lip forcing uses the very jump family of the
Cauchy representation, not an independently chosen perturbation. -/
theorem firstMode_physical_native_lip_forcing
    (stop : D10ActualStoppedContour)
    {q : ℕ} {a b u h R lam d ε Xr L η B G δ Kmax r aL m : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}

    (H : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))

    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)

    (circle : Bool → ℝ)
    (Hinf : D8Row)

    (he : 0 < ε)
    (hL : 0 ≤ L)
    (hm : 0 < m)
    (hr : r ≤ 1) :

    let Δ := firstModePhysicalNativeJumpFamily stop q a b u h R lam d ε χ circle
    let A := d10StoppedSource stop.E stop.N stop.R
    let S := c59LipSupport stop
    let φ := fun w : ℂ =>
      phaseWithRoot a u h R lam ε w
        (curvedRoot a b χ w)

    let BL :=
      firstModeLensJumpConstant
        η B G L m (2*Kmax+1)

    let Λ := ∑ i, c59LipLength stop i

    -- Local physical inputs of B15.
    (∀ i, ∀ᵐ s ∂volume.restrict (S i),
      let w := (A i).point s

      w ∈ physicalCutTube (curvedCut b χ) r ∧
      w ∉ curvedCut b χ ∧
      m*ε^8 ≤ ‖w-cartPoint a b‖ ∧
      m*ε^8 ≤ ‖w-cartPoint a (-b)‖ ∧
      aL*(ε^8)^(3/2:ℝ) ≤ (φ w).re) →

    (∀ i, AEStronglyMeasurable
      (Δ i) (volume.restrict (S i))) →

    ∃ g₀ : D8TraceRows
        (D8StoppedArcIndex stop.E stop.N stop.R)
        (Fin 2),

      (∀ i, (g₀.ofLp i : ℝ → D8Row) =ᵐ[volume]
        (S i).indicator
          (fun s => d8RowMul Hinf (Δ i s))) ∧

      ‖g₀‖ ≤
        Real.sqrt 2*‖Hinf‖*Real.sqrt Λ*
          (BL/ε^4)*Real.exp (-((q:ℝ)*aL*ε^12)) := by
  intro Δ A S φ BL Λ hGeom hMeas
  have hLiteral : ∀ i, ∀ᵐ s ∂volume.restrict (S i),
      Δ i s = firstModeLensDelta (q:ℝ) a b d χ ((A i).point s) (φ ((A i).point s)) := by
    intro i
    have hm := (c59_lip_support_receipt stop i).1
    apply (ae_restrict_iff' hm).2
    exact Filter.Eventually.of_forall (fun s hs => by
      rcases i with ⟨parent,child⟩
      rcases parent with ⟨tip,piece⟩|⟨bank,lip⟩
      · rcases piece with cell|op
        · exact (show s ∈ (∅ : Set ℝ) from hs).elim
        · cases op with
          | none => exact (show s ∈ (∅ : Set ℝ) from hs).elim
          | some collar => rfl
      · rfl)
  exact c59_native_lip_forcing stop H HS Δ Hinf (Nat.cast_nonneg q) he hL hm hr hLiteral hGeom hMeas

end
end Nuttall.DeficitII
