import Nuttall.DeficitIPhysicalHomogeneousYReflection
import Nuttall.DeficitIPhysicalExteriorGReflection
import Nuttall.DeficitIPhysicalLinearGaugeReflection
import Nuttall.DeficitIPhysicalYUSTipRow
import Nuttall.DeficitIOuterLog

namespace Nuttall.DeficitI

open Complex Set TruncatedDeformation HomogeneousRow CurvedRoot
open LowerEndpointGraph PhysicalPhaseAdapter OuterLog
open scoped ComplexConjugate
noncomputable section

/-- The literal exterior branch of the physical row S=U, on a
reflected point, with the same normalization ℓ. The coefficient vector
on the upper side must be conjugated to reuse this for arbitrary data
on the lower side. The only real sign left is the shared (-1)^p. -/
theorem physicalExteriorYUS_height_reflection {n q : ℕ}
    {a b u h R lam eps τ d : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hb : 0 < b) (hw : b < w.im)
    (he : ∀ t ∈ Ioo (-b) b, χ (-t) = χ t)
    (hd : ∀ t ∈ Ioo (-b) b, DifferentiableAt ℝ χ t)
    (p : ℤ) (hq : (q:ℝ)*lam = (p:ℝ)) (c : Fin n → ℂ) (j : Fin 2) :
    let G := fun z => localG u h R lam eps z (rootSheet a u z (curvedRoot a b χ z))
    let Φ := fun z => phaseWithRoot a u h R lam eps z (curvedRoot a b χ z)
    let f := fun z => Complex.exp (weightLog d z)
    let ell := upperVerticalGConstant a u h R lam eps
    let YU := physicalHomogeneousY c a b χ q τ d
    let YL := physicalHomogeneousY (fun j => conj (c j)) a b χ q τ d
    let l := conj w
    physicalYUSRow none q ell (G l) (f l) (Φ l) (YL l 0) (YL l 1) j =
      (-1:ℂ)^p * conj (physicalYUSRow none q ell (G w) (f w) (Φ w) (YU w 0) (YU w 1) j) := by
  intro G Φ f ell YU YL l
  have hG : G l = conj (G w) := physicalExteriorG_height_reflection hu hb hw
  have hY (i : Fin 2) : YL l i = conj (YU w i) :=
    physicalHomogeneousY_height_reflection he hd c q τ d w i
  let AU := (q:ℂ)*(G w-ell/2)
  let AL := (q:ℂ)*(G l-ell/2)
  let k := (-1:ℂ)^p
  have hExp : Complex.exp AL = k*conj (Complex.exp AU) ∧
      Complex.exp (-AL) = k*conj (Complex.exp (-AU)) := by
    dsimp only [AL, AU]
    rw [hG]
    have H := physicalVerticalG_linear_gauge_reflection a u h R lam eps (q:ℝ) p hq (G w)
    dsimp only at H
    push_cast at H
    exact H
  let Urow := physicalYUSRow none q ell (G w) (f w) (Φ w) (YU w 0) (YU w 1)
  let Lrow := physicalYUSRow none q ell (G l) (f l) (Φ l) (YL l 0) (YL l 1)
  have hu0 : Urow 0 = YU w 0*Complex.exp (-AU) := by
    simpa [physicalSLensCoefficient] using
      (physicalYUSRow_entries none q ell (G w) (f w) (Φ w) (YU w 0) (YU w 1)).1
  have hu1 : Urow 1 = YU w 1*Complex.exp AU :=
    (physicalYUSRow_entries none q ell (G w) (f w) (Φ w) (YU w 0) (YU w 1)).2
  have hl0 : Lrow 0 = YL l 0*Complex.exp (-AL) := by
    simpa [physicalSLensCoefficient] using
      (physicalYUSRow_entries none q ell (G l) (f l) (Φ l) (YL l 0) (YL l 1)).1
  have hl1 : Lrow 1 = YL l 1*Complex.exp AL :=
    (physicalYUSRow_entries none q ell (G l) (f l) (Φ l) (YL l 0) (YL l 1)).2
  change Lrow j = k*conj (Urow j)
  fin_cases j
  · change Lrow 0 = k*conj (Urow 0)
    rw [hl0,hu0,hY,hExp.2,map_mul]
    ring
  · change Lrow 1 = k*conj (Urow 1)
    rw [hl1,hu1,hY,hExp.1,map_mul]
    ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalExteriorYUS_height_reflection
