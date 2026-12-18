import Nuttall.DeficitIPhysicalLensYUSOffCutReflection
import Nuttall.DeficitIPhysicalLowerDiskLensExterior
import Nuttall.DeficitIAiryLowerReflection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Nuttall.DeficitI

open Complex Set TruncatedDeformation HomogeneousRow CurvedRoot
open LowerEndpointGraph PhysicalPhaseAdapter OuterLog Airy Airy.Saddle
open scoped ComplexConjugate Matrix
noncomputable section

/-- Manuscript lower oblique quotient at reflected physical points.
The lower model argument is the conjugate of the upper chart
argument, and the supplied inverse chart identifies the physical
point as well. The local upper P is the unshifted branch because the
shift is inactive near the oblique; its lower matrix is literally
the manuscript's reflected P, not a separately fitted parametrix. -/
theorem physical_lower_oblique_H_pointwise_reflection {n q : ℕ}
    {a b u h R lam eps τ d : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (he : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hχd : ∀ y ∈ Ioo (-b) b, DifferentiableAt ℝ χ y)
    (hd : 0 < d) (p : ℤ) (hq : (q:ℝ)*lam = (p:ℝ))
    (c : Fin n → ℂ) {l : ℂ} {Zu Zl : ℂ → ℂ}
    (hZ : Zl (conj l) = conj (Zu l))
    (hw : Zu l ∉ curvedCut b χ) (him : (Zu l).im ≠ 0)
    (hclear : 128 ≤ d*(Zu l).re) (Pu : Mat) (hdet : Pu.det ≠ 0) :
    let G := fun z => localG u h R lam eps z (rootSheet a u z (curvedRoot a b χ z))
    let Φ := fun z => phaseWithRoot a u h R lam eps z (curvedRoot a b χ z)
    let f := fun z => Complex.exp (weightLog d z)
    let ell := upperVerticalGConstant a u h R lam eps
    let YU := physicalHomogeneousY (fun j => conj (c j)) a b χ q τ d
    let YL := physicalHomogeneousY c a b χ q τ d
    let w := Zu l
    let wl := Zl (conj l)
    let Su := Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalUpperDiskLensRegion l) q ell (G w) (f w) (Φ w)
        (YU w 0) (YU w 1))
    let Sl := Matrix.replicateRow (Fin 1)
      (physicalYUSRow (physicalLowerDiskLensRegion (conj l)) q ell (G wl) (f wl) (Φ wl)
        (YL wl 0) (YL wl 1))
    let Pl := d7Reflection false Pu
    Sl*Pl⁻¹ = ((-1:ℂ)^p) • ((Su*Pu⁻¹).map conj) := by
  intro G Φ f ell YU YL w wl Su Sl Pl
  have hRow : Sl = ((-1:ℂ)^p) • Su.map conj := by
    apply Matrix.ext
    intro i j
    have H := physicalLensYUS_off_cut_height_reflection
      (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (eps:=eps) (τ:=τ) (d:=d)
      (χ:=χ) (w:=w) hu hb hχ hends hRight he hχd hw him hd hclear
      (physicalUpperDiskLensRegion l) p hq (fun j => conj (c j)) j
    dsimp only at H
    simp only [Complex.conj_conj] at H
    change physicalYUSRow (physicalLowerDiskLensRegion (conj l)) q ell (G wl) (f wl) (Φ wl)
      (YL wl 0) (YL wl 1) j =
        ((-1:ℂ)^p)*conj (physicalYUSRow (physicalUpperDiskLensRegion l) q ell
          (G w) (f w) (Φ w) (YU w 0) (YU w 1) j)
    have hwl : wl = conj w := hZ
    rw [hwl,physicalLowerDiskLensRegion,Complex.conj_conj]
    exact H
  have hInv : Pl⁻¹ = d7Reflection false (Pu⁻¹) := by
    apply Matrix.inv_eq_right_inv
    change d7Reflection false Pu*d7Reflection false (Pu⁻¹) = 1
    rw [← d7Reflection_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),d7Reflection_one]
  have hMap : d7Reflection false (Pu⁻¹) = (Pu⁻¹).map conj := by
    simp [d7Reflection,d7ReflectionGauge,d7EntryConj]
  rw [hRow,hInv,hMap,Matrix.map_mul (f:=conj)]
  exact Matrix.smul_mul ((-1:ℂ)^p) (Su.map conj) ((Pu⁻¹).map conj)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_lower_oblique_H_pointwise_reflection
