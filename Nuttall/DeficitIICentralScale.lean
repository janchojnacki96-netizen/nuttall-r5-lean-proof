import Nuttall.DeficitIILambertScale
import Mathlib.Tactic

/-! Tempo.tex §10: exact identification of the central rank scale.
    No assertion about existence of the actual contour is made here. -/
namespace Nuttall.DeficitII

/-- At the central locus `a = u - h = 0`, the geometry yields
exactly the same denominator used in the five candidate ranks. -/
theorem tempo_central_scale
    {W ε R u h lam : ℝ} (hW : 0 < W) (hR : 0 < R)
    (hε : ε = 1 / W) (hu : u = R - h) (ha : u = h)
    (hk : h = lam * R / (2 + ε * R))
    (hE : 2 / R = 1 + ε * (Real.log u + 1 - tempoSaddleC)) :
    0 < W + Real.log u + 1 - tempoSaddleC ∧
      lam = 1 + 1 / (W + Real.log u + 1 - tempoSaddleC) := by
  have hr : R ≠ 0 := hR.ne'
  have hw : W ≠ 0 := hW.ne'
  have he : 0 < ε := by rw [hε]; positivity
  have h2 : (2 : ℝ) + ε * R ≠ 0 := by positivity
  have hh : h = R / 2 := by linarith only [hu, ha]
  have hEq : h * (2 + ε * R) = lam * R := (eq_div_iff h2).mp hk
  have hl : lam = 1 + ε * R / 2 := by
    apply (mul_right_cancel₀ hr)
    rw [← hEq, hh]
    ring
  let A := W + Real.log u + 1 - tempoSaddleC
  have hAr : A = 2 * W / R := by
    calc
      A = W * (1 + ε * (Real.log u + 1 - tempoSaddleC)) := by
        dsimp [A]
        rw [hε]
        field_simp [hw] <;> ring
      _ = W * (2 / R) := by rw [← hE]
      _ = 2 * W / R := by ring
  have hA : 0 < A := by rw [hAr]; positivity
  have hInv : 1 / A = ε * R / 2 := by
    rw [hAr, hε]
    field_simp [hw, hr] <;> ring
  exact ⟨hA, hl.trans (congrArg (fun x : ℝ => 1 + x) hInv.symm)⟩

end Nuttall.DeficitII
