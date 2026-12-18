import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitII

noncomputable section

def c9MassModel
    (Aplus Aminus kplus kminus D : ℂ) : ℂ :=
  1 + (kplus * Aplus + kminus * Aminus) +
    D * (Aplus * Aminus)

/-- Quantitative stability of the complete two-saddle
expression under replacement of both masses. -/
theorem c9_replace_masses
    (Q Aplus Aminus mplus mminus : ℂ)
    (kplus kminus D : ℂ)
    (E C B W η : ℝ)
    (hC : 0 ≤ C)
    (hB : 0 ≤ B)
    (hη : 0 ≤ η)
    (hAplus : ‖Aplus‖ ≤ W)
    (hAminus : ‖Aminus‖ ≤ W)
    (hkplus : ‖kplus‖ ≤ C)
    (hkminus : ‖kminus‖ ≤ C)
    (hD : ‖D‖ ≤ B)
    (hplus : ‖Aplus - mplus‖ ≤ η)
    (hminus : ‖Aminus - mminus‖ ≤ η)
    (hQ :
      ‖Q - c9MassModel
        Aplus Aminus kplus kminus D‖ ≤ E) :
    ‖Q - c9MassModel
      mplus mminus kplus kminus D‖ ≤
      E + 2 * C * η +
        B * η * (2 * W + η) := by

  have hW : 0 ≤ W :=
    (norm_nonneg Aplus).trans hAplus

  have hmminus : ‖mminus‖ ≤ W + η := by
    calc
      ‖mminus‖ =
          ‖Aminus - (Aminus - mminus)‖ := by
        congr 1
        ring
      _ ≤ ‖Aminus‖ + ‖Aminus - mminus‖ :=
        norm_sub_le _ _
      _ ≤ _ := add_le_add hAminus hminus

  have hprod :
      ‖Aplus * Aminus -
        mplus * mminus‖ ≤
        η * (2 * W + η) := by
    have he :
        Aplus * Aminus -
          mplus * mminus =
        Aplus * (Aminus - mminus) +
          (Aplus - mplus) * mminus := by
      ring
    rw [he]
    calc
      _ ≤
          ‖Aplus * (Aminus - mminus)‖ +
          ‖(Aplus - mplus) * mminus‖ :=
        norm_add_le _ _
      _ ≤ W * η + η * (W + η) := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul hAplus hminus
            (norm_nonneg _) hW)
          (mul_le_mul hplus hmminus
            (norm_nonneg _) hη)
      _ = _ := by ring

  have eplus :
      ‖kplus * Aplus -
        kplus * mplus‖ ≤ C * η := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul hkplus hplus
      (norm_nonneg _) hC

  have eminus :
      ‖kminus * Aminus -
        kminus * mminus‖ ≤ C * η := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul hkminus hminus
      (norm_nonneg _) hC

  have emixed :
      ‖D * (Aplus * Aminus) -
        D * (mplus * mminus)‖ ≤
        B * (η * (2 * W + η)) := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul hD hprod
      (norm_nonneg _) hB

  have hmodel :
      ‖c9MassModel
          Aplus Aminus kplus kminus D -
        c9MassModel
          mplus mminus kplus kminus D‖ ≤
        2 * C * η +
          B * η * (2 * W + η) := by
    unfold c9MassModel
    have he :
        (1 + (kplus * Aplus +
              kminus * Aminus) +
            D * (Aplus * Aminus)) -
          (1 + (kplus * mplus +
                kminus * mminus) +
              D * (mplus * mminus)) =
        ((kplus * Aplus - kplus * mplus) +
         (kminus * Aminus - kminus * mminus)) +
        (D * (Aplus * Aminus) -
         D * (mplus * mminus)) := by
      ring
    rw [he]
    calc
      _ ≤
          ‖(kplus * Aplus - kplus * mplus) +
            (kminus * Aminus -
              kminus * mminus)‖ +
          ‖D * (Aplus * Aminus) -
            D * (mplus * mminus)‖ :=
        norm_add_le _ _
      _ ≤
          (‖kplus * Aplus -
              kplus * mplus‖ +
           ‖kminus * Aminus -
              kminus * mminus‖) +
          ‖D * (Aplus * Aminus) -
            D * (mplus * mminus)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤
          C * η + C * η +
            B * (η * (2 * W + η)) :=
        add_le_add
          (add_le_add eplus eminus) emixed
      _ = _ := by ring

  have he :
      Q - c9MassModel
        mplus mminus kplus kminus D =
      (Q - c9MassModel
        Aplus Aminus kplus kminus D) +
      (c9MassModel
        Aplus Aminus kplus kminus D -
       c9MassModel
        mplus mminus kplus kminus D) := by
    ring

  rw [he]
  calc
    _ ≤
        ‖Q - c9MassModel
          Aplus Aminus kplus kminus D‖ +
        ‖c9MassModel
            Aplus Aminus kplus kminus D -
          c9MassModel
            mplus mminus kplus kminus D‖ :=
      norm_add_le _ _
    _ ≤ E + (2 * C * η +
          B * η * (2 * W + η)) :=
      add_le_add hQ hmodel
    _ = _ := by ring

end

end Nuttall.DeficitII
