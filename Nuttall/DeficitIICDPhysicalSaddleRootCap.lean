import Nuttall.DeficitIICDActualSzegoPair
import Nuttall.DeficitIISzegoHomotopyGeometry

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false

/-- At the two actual stationary nodes the root factor costs only O(ε).
The norm bound uses the product of distances to the two endpoints,
not a choice of branch for the square root. -/
theorem c214_physical_saddle_root_cap
    {a b e K B₀ : ℝ} {χ : ℝ → ℝ} (z : ℂ)
    (hb : 0 < b) (hB₀ : b ≤ B₀)
    (he : 0 ≤ e) (he₁ : e ≤ 1) (hK : 0 ≤ K)
    (hz : ‖z‖ ≤ K*e)
    (hg : b < |(c18W a b z).im|) :
    let w := c18W a b z
    ∀ x : ℂ, x=w ∨ x=conj w →
      ‖curvedRoot a b χ x‖ ≤ K*e*(2*B₀+K^2+1) := by
  intro w x hx
  let A := cartPoint a b
  let B := cartPoint a (-b)
  have hc : conj A=B := by
    apply Complex.ext <;> simp [A,B,cartPoint_re,cartPoint_im]
  have hc' : conj B=A := by rw [← hc]; simp
  have hwA : w-A=I*z^2 := by
    simp [w,A,c18W,cartPoint] <;> ring
  have hwB : w-B=I*(((2*b:ℝ):ℂ)+z^2) := by
    rw [mul_add,← hwA]
    unfold A B cartPoint
    push_cast <;> ring
  have hNear : ‖w-A‖ ≤ (K*e)^2 := by
    rw [hwA,norm_mul,Complex.norm_I,one_mul,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hU : 0 ≤ 2*B₀+K^2 := by
    have := hb.le.trans hB₀
    positivity
  have hFar : ‖w-B‖ ≤ 2*B₀+K^2 := by
    rw [hwB,norm_mul,Complex.norm_I,one_mul]
    have hZ : ‖z‖ ≤ K := hz.trans (by nlinarith only [mul_nonneg hK (sub_nonneg.mpr he₁)])
    calc
      _ ≤ ‖((2*b:ℝ):ℂ)‖+‖z^2‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_pow]
        exact add_le_add (by linarith) (pow_le_pow_left₀ (norm_nonneg _) hZ 2)
  have hgx : b < |x.im| := by
    rcases hx with hx|hx
    · simpa only [hx] using hg
    · simpa only [hx,Complex.conj_im,abs_neg] using hg
  have ha : x ≠ A := by
    intro H
    rw [H,show A.im=b by simp [A,cartPoint_im],abs_of_pos hb] at hgx
    exact (lt_irrefl _) hgx
  have hbottom : x ≠ B := by
    intro H
    rw [H,show B.im=-b by simp [B,cartPoint_im],abs_neg,abs_of_pos hb] at hgx
    exact (lt_irrefl _) hgx
  have hProd : ‖x-A‖*‖x-B‖ ≤ (K*e)^2*(2*B₀+K^2) := by
    rcases hx with hx|hx
    · rw [hx]
      exact mul_le_mul hNear hFar (norm_nonneg _) (sq_nonneg _)
    · rw [hx,show conj w-A=conj (w-B) by rw [map_sub,hc'],
        show conj w-B=conj (w-A) by rw [map_sub,hc],
        Complex.norm_conj,Complex.norm_conj,mul_comm]
      exact mul_le_mul hNear hFar (norm_nonneg _) (sq_nonneg _)
  have hSq := congrArg (fun v : ℂ => ‖v‖) (curvedRoot_square (χ := χ) ha hbottom)
  change ‖curvedRoot a b χ x ^ 2‖ = ‖(x-A)*(x-B)‖ at hSq
  rw [norm_pow,norm_mul] at hSq
  have hScale : 2*B₀+K^2 ≤ (2*B₀+K^2+1)^2 := by nlinarith only [sq_nonneg (2*B₀+K^2),hU]
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hK he) (by linarith only [hU]))).mp
  calc
    ‖curvedRoot a b χ x‖^2 = ‖x-A‖*‖x-B‖ := hSq
    _ ≤ (K*e)^2*(2*B₀+K^2) := hProd
    _ ≤ (K*e*(2*B₀+K^2+1))^2 := by
      exact (mul_le_mul_of_nonneg_left hScale (sq_nonneg (K*e))).trans_eq (by ring)

end
end Nuttall.DeficitII
