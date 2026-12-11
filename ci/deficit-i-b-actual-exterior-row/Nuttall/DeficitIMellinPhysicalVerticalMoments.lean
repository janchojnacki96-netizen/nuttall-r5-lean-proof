import Nuttall.DeficitIMellinPhysicalWeightIdentity
import Nuttall.DeficitIPhysicalCutClearance
import Mathlib.Tactic

/-!
Replace the raw Mellin weight in the exact D1 vertical moments by
the full physical exponential weight. Tube clearance is used for
a numerical real-part bound on the entire line, not to claim that
the entire unbounded line lies in the compact-cut tube.
-/
namespace Nuttall.DeficitI

open Complex MeasureTheory LimitTwo Filter Set
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripGlobalGraphEnds

noncomputable section

set_option autoImplicit false

/-- The full physical weight on the upward line Re w=a, exactly in
the sign and orientation of the raw D1 moments after c=d*a. -/
def physicalVerticalMellinMoment (q j : ℕ) (a d ε : ℝ) : ℂ :=
  (1/(2*Real.pi):ℝ) • ∫ y : ℝ,
    let w := mellinLinePoint a y
    w^j * Complex.exp (weightLog d w-(q:ℂ)*physicalMellinPotential ε w)

/-- The B42 numerical clearance on a is enough to justify equality
at every point of the vertical line. No deformation is involved. -/
theorem mellinMoment_eq_physical_vertical
    {q : ℕ} (hq : 0<q) (j : ℕ) (t a : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t)) :
    let X := Real.pi*Real.exp (4*t)
    let ε := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128≤d*a →
      mellinMoment q j t (d*a) d=physicalVerticalMellinMoment q j a d ε := by
  intro X ε d hA
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hLine : d*a/d=a := by field_simp [hd.ne'] <;> ring
  unfold mellinMoment physicalVerticalMellinMoment
  rw [hLine]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have hWy : 128≤d*(mellinLinePoint a y).re := by
    simpa only [mellinLinePoint_re] using hA
  have hWeight :
      scaledMellinWeight q t d (mellinLinePoint a y) =
        Complex.exp (weightLog d (mellinLinePoint a y)-
          (q:ℂ)*physicalMellinPotential ε (mellinLinePoint a y)) :=
    scaledMellinWeight_eq_physical_exp (w:=mellinLinePoint a y) hq t hX hWy
  exact congrArg (fun F : ℂ => (mellinLinePoint a y)^j*F) hWeight

/-- Combine exact vertical moment replacement with the already
proved determinant equivalence. The Hankel size is still p and
the matrix entries still have index i+j. -/
theorem wronskian_eq_zero_iff_physical_vertical_det_eq_zero
    {q : ℕ} (hq : 0<q) (p : ℕ) (t a : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t)) :
    let X := Real.pi*Real.exp (4*t)
    let ε := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128≤d*a →
      (wronskian (psi (2*q)) p t=0 ↔
        (Matrix.of fun i j : Fin p =>
          physicalVerticalMellinMoment q (i.val+j.val) a d ε).det=0) := by
  intro X ε d hA
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hc : 1<d*a := (by norm_num : (1:ℝ)<128).trans_le hA
  have HM :
      (Matrix.of fun i j : Fin p => mellinMoment q (i.val+j.val) t (d*a) d) =
      (Matrix.of fun i j : Fin p => physicalVerticalMellinMoment q (i.val+j.val) a d ε) := by
    ext i j
    change mellinMoment q (i.val+j.val) t (d*a) d =
      physicalVerticalMellinMoment q (i.val+j.val) a d ε
    exact mellinMoment_eq_physical_vertical hq (i.val+j.val) t a hX hA
  have H := wronskian_eq_zero_iff_mellinMoment_det_eq_zero hc hd q p t
  rw [HM] at H
  exact H

/-- The same actual (a,b,u,h,R), p/q, physical t and RightAnchor Xr
used by B42 may be passed unchanged. The only projection needed from
HT here is its numerical guarded disk margin. No Szegő trace or
unproved contour equivalence is an input to the vertical identity. -/
theorem wronskian_eq_zero_iff_actual_mellin_tube_vertical
    {q : ℕ} (hq : 0<q) (p : ℕ) (t : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R Xr δ M : ℝ} :
    let X := Real.pi*Real.exp (4*t)
    let lam := (p:ℝ)/(q:ℝ)
    let ε := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let χ := closedZeroCoordinate a b u h R lam ε Xr
    PhysicalCutTubeClearance a δ (Xr+endpointRMax (9/4-2*Real.log 2))
      d ρ M 128 (curvedCut b χ) →
      (wronskian (psi (2*q)) p t=0 ↔
        (Matrix.of fun i j : Fin p =>
          physicalVerticalMellinMoment q (i.val+j.val) a d ε).det=0) := by
  intro X lam ε d ρ χ HT
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hρ : 0≤ρ := by dsimp only [ρ]; positivity
  have hPos := mul_nonneg hd.le hρ
  have hA : 128≤d*a := by nlinarith only [HT.guarded_disk_margin,hPos]
  exact wronskian_eq_zero_iff_physical_vertical_det_eq_zero hq p t a hX hA

end

#print axioms Nuttall.DeficitI.mellinMoment_eq_physical_vertical
#print axioms Nuttall.DeficitI.wronskian_eq_zero_iff_physical_vertical_det_eq_zero
#print axioms Nuttall.DeficitI.wronskian_eq_zero_iff_actual_mellin_tube_vertical

end Nuttall.DeficitI
