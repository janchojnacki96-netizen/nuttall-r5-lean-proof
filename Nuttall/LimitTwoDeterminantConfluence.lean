import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! Transfer from entrywise convergence to a weak signed determinant
inequality, allowing normalization by positive determinant factors. -/

namespace Nuttall.LimitTwo

open Filter Matrix
open scoped Topology

/-- Left and right normalizations with positive determinants preserve
a weak signed inequality. Entrywise convergence then passes it to the
limiting matrix without any nonsingularity hypothesis. -/
theorem signed_det_nonneg_of_entrywise_confluence
    {α ι : Type*} [Fintype ι] [DecidableEq ι] {l : Filter α} [l.NeBot]
    {M L R : α → Matrix ι ι ℝ} {A : Matrix ι ι ℝ} {s : ℝ}
    (hentry : ∀ i j, Tendsto (fun h => (L h * M h * R h) i j) l (𝓝 (A i j)))
    (hs : ∀ᶠ h in l, 0 ≤ s * (M h).det)
    (hL : ∀ᶠ h in l, 0 < (L h).det)
    (hR : ∀ᶠ h in l, 0 < (R h).det) : 0 ≤ s * A.det := by
  have hmat : Tendsto (fun h => L h * M h * R h) l (𝓝 A) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hentry i j
  have hcont : Continuous fun B : Matrix ι ι ℝ => B.det := continuous_id.matrix_det
  have hdet := (hcont.continuousAt (x := A)).tendsto.comp hmat
  have hlim : Tendsto (fun h => s * (L h * M h * R h).det) l (𝓝 (s * A.det)) :=
    tendsto_const_nhds.mul hdet
  apply ge_of_tendsto hlim
  filter_upwards [hs, hL, hR] with h hh hhl hhr
  change 0 ≤ s * (L h * M h * R h).det
  rw [Matrix.det_mul, Matrix.det_mul]
  calc
    0 ≤ ((L h).det * (s * (M h).det)) * (R h).det :=
      mul_nonneg (mul_nonneg hhl.le hh) hhr.le
    _ = _ := by ac_rfl

#print axioms signed_det_nonneg_of_entrywise_confluence

end Nuttall.LimitTwo
