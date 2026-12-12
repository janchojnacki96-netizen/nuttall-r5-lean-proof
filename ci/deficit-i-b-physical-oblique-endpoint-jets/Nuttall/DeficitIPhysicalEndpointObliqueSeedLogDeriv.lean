import Nuttall.DeficitIPhysicalEndpointObliqueSeedStrict

namespace Nuttall.DeficitI
open Complex PhaseGraphSlope
noncomputable section

/-- At the sole angular degeneracy of the upper oblique seed, the
multiplier dispersive logarithmic derivative beats the root contribution. -/
theorem physical_endpoint_multiplier_oblique_logDeriv_strict
    {a b u h R ε : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u)
    (hh : 0 ≤ h) (hR : 0 < R) (hε : 0 < ε) :
    let A : ℂ := ⟨a,b⟩
    let G : ℂ → ℂ := fun ξ => phaseM u h R ε (A+ξ)
    let M := G 0
    M.re = -M.im → 0 < M.re →
      1/(4*b) < (deriv G 0 / M).im := by
  intro A G M hAng hPos
  have hI : M.im = -M.re := by linarith only [hAng]
  let M' := deriv G 0
  have hSeed : 0 < 2*b*(M'.re+M'.im)+2*M.im+M.re :=
    physical_endpoint_multiplier_oblique_seed_strict ha hb hu hh hR hε
  rw [hI] at hSeed
  have hNum : M.re < 2*b*(M'.re+M'.im) := by linarith only [hSeed]
  have hD : 0 < 2*M.re := mul_pos (by norm_num) hPos
  have hB : 0 < 4*b := mul_pos (by norm_num) hb
  have hEq : (M'/M).im = (M'.re+M'.im)/(2*M.re) := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re, Complex.normSq_apply,hI]
    have hn : M.re*M.re+ -M.re * -M.re ≠ 0 := by
      rw [neg_mul_neg]
      exact (add_pos (mul_pos hPos hPos) (mul_pos hPos hPos)).ne'
    field_simp [hPos.ne',hn]
    ring
  rw [hEq]
  exact (div_lt_div_iff₀ hB hD).mpr (by linarith only [hNum])

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_endpoint_multiplier_oblique_logDeriv_strict
