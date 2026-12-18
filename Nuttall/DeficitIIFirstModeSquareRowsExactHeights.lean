import Nuttall.DeficitIActualStoppedSquareNativeFragmentsOnSameP

namespace Nuttall.DeficitII
open Nuttall.DeficitI
set_option autoImplicit false

/-- Transport the exact height endpoints of a sorted band without
changing the permutation, its labels, or the three coordinate functions. -/
theorem firstMode_square_rows_reindex_exact_heights
    {Par : Type*} (C : Par → Set ℂ)
    {lo hi lo' hi' : ℝ} (hlo : lo = lo') (hhi : hi = hi')
    {m : ℕ} (label : Fin m → Par)
    (X X₁ X₂ : Fin m → ℝ → ℝ)
    (rows : ∀ p : Par, D8HeightBandArcRows (C p) lo hi)
    (ord : Fin m ≃ Sigma (fun p : Par => Fin (rows p).count))
    (hLabel : ∀ e, label e = (ord e).1)
    (hX : ∀ e t, X e t = (rows (ord e).1).X (ord e).2 t ∧
      X₁ e t = (rows (ord e).1).X₁ (ord e).2 t ∧
      X₂ e t = (rows (ord e).1).X₂ (ord e).2 t) :
    ∃ rows' : ∀ p : Par, D8HeightBandArcRows (C p) lo' hi',
    ∃ ord' : Fin m ≃ Sigma (fun p : Par => Fin (rows' p).count),
      (∀ e, label e = (ord' e).1) ∧
      ∀ e t, X e t = (rows' (ord' e).1).X (ord' e).2 t ∧
        X₁ e t = (rows' (ord' e).1).X₁ (ord' e).2 t ∧
        X₂ e t = (rows' (ord' e).1).X₂ (ord' e).2 t := by
  cases hlo
  cases hhi
  exact ⟨rows,ord,hLabel,hX⟩

end Nuttall.DeficitII
