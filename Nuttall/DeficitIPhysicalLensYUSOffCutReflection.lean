import Nuttall.DeficitIPhysicalHomogeneousYReflection
import Nuttall.DeficitIPhysicalCurvedRootOffCutReflection
import Nuttall.DeficitIPhysicalWeightLogSchwarz
import Nuttall.DeficitIPhysicalLinearGaugeReflection
import Nuttall.DeficitIPhysicalYUSTipRow
import Nuttall.DeficitIOuterLog

namespace Nuttall.DeficitI

open Complex Set TruncatedDeformation HomogeneousRow CurvedRoot
open LowerEndpointGraph PhysicalPhaseAdapter OuterLog
open scoped ComplexConjugate
noncomputable section

/-- Literal physical lens row under reflection with restored left/right
labels, for all three regions. The chart is not changed on either side:
the row at the actual reflected physical point is compared with the
conjugated upper coefficient vector and the same global normalization.
Both row entries acquire the same scalar parity. -/
theorem physicalLensYUS_off_cut_height_reflection {n q : ℕ}
    {a b u h R lam eps τ d : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (he : ∀ t ∈ Icc (-b) b, χ (-t) = χ t)
    (hd : ∀ t ∈ Ioo (-b) b, DifferentiableAt ℝ χ t)
    (hw : w ∉ curvedCut b χ) (him : w.im ≠ 0)
    (hdpos : 0 < d) (hclear : 128 ≤ d*w.re)
    (region : Option Bool) (p : ℤ) (hq : (q:ℝ)*lam = (p:ℝ)) (c : Fin n → ℂ) (j : Fin 2) :
    let G := fun z => localG u h R lam eps z (rootSheet a u z (curvedRoot a b χ z))
    let Φ := fun z => phaseWithRoot a u h R lam eps z (curvedRoot a b χ z)
    let f := fun z => Complex.exp (weightLog d z)
    let ell := upperVerticalGConstant a u h R lam eps
    let YU := physicalHomogeneousY c a b χ q τ d
    let YL := physicalHomogeneousY (fun j => conj (c j)) a b χ q τ d
    let l := conj w
    physicalYUSRow region q ell (G l) (f l) (Φ l) (YL l 0) (YL l 1) j =
      (-1:ℂ)^p * conj (physicalYUSRow region q ell (G w) (f w) (Φ w) (YU w 0) (YU w 1) j) := by
  intro G Φ f ell YU YL l
  have hBoth : G l = conj (G w) ∧ Φ l = conj (Φ w) :=
    physical_G_and_phase_off_cut_height_reflection hu hb hχ hends hRight he hw him
  have hf : f l = conj (f w) := by
    dsimp only [f,l]
    rw [physical_weightLog_schwarz hdpos hclear,Complex.exp_conj]
  let αU := physicalSLensCoefficient region q (f w) (Φ w)
  let αL := physicalSLensCoefficient region q (f l) (Φ l)
  have hα : αL = conj αU := by
    dsimp only [αL,αU]
    rw [hf,hBoth.2]
    cases region with
    | none => simp [physicalSLensCoefficient]
    | some s =>
      cases s <;>
        simp [physicalSLensCoefficient,map_neg,map_mul,Complex.conj_inv,← Complex.exp_conj]

  have hY (i : Fin 2) : YL l i = conj (YU w i) :=
    physicalHomogeneousY_height_reflection (fun x hx => he x ⟨hx.1.le,hx.2.le⟩) hd c q τ d w i
  let AU := (q:ℂ)*(G w-ell/2)
  let AL := (q:ℂ)*(G l-ell/2)
  let k := (-1:ℂ)^p
  have hExp : Complex.exp AL = k*conj (Complex.exp AU) ∧
      Complex.exp (-AL) = k*conj (Complex.exp (-AU)) := by
    dsimp only [AL, AU]
    rw [hBoth.1]
    have H := physicalVerticalG_linear_gauge_reflection a u h R lam eps (q:ℝ) p hq (G w)
    dsimp only at H
    push_cast at H
    exact H
  let Urow := physicalYUSRow region q ell (G w) (f w) (Φ w) (YU w 0) (YU w 1)
  let Lrow := physicalYUSRow region q ell (G l) (f l) (Φ l) (YL l 0) (YL l 1)
  have hu0 : Urow 0 = YU w 0*Complex.exp (-AU) + (YU w 1*Complex.exp AU)*αU :=
    (physicalYUSRow_entries region q ell (G w) (f w) (Φ w) (YU w 0) (YU w 1)).1
  have hu1 : Urow 1 = YU w 1*Complex.exp AU :=
    (physicalYUSRow_entries region q ell (G w) (f w) (Φ w) (YU w 0) (YU w 1)).2
  have hl0 : Lrow 0 = YL l 0*Complex.exp (-AL) + (YL l 1*Complex.exp AL)*αL :=
    (physicalYUSRow_entries region q ell (G l) (f l) (Φ l) (YL l 0) (YL l 1)).1
  have hl1 : Lrow 1 = YL l 1*Complex.exp AL :=
    (physicalYUSRow_entries region q ell (G l) (f l) (Φ l) (YL l 0) (YL l 1)).2
  change Lrow j = k*conj (Urow j)
  fin_cases j
  · change Lrow 0 = k*conj (Urow 0)
    rw [hl0,hu0,hY 0,hY 1,hExp.2,hExp.1,hα]
    simp only [map_add,map_mul]
    ring
  · change Lrow 1 = k*conj (Urow 1)
    rw [hl1,hu1,hY,hExp.1,map_mul]
    ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalLensYUS_off_cut_height_reflection
