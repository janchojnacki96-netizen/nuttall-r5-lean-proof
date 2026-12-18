import Nuttall.DeficitIICDUniformPhysicalSaddleGap

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound SzegoRegularizedTrace
open scoped Topology ComplexConjugate
noncomputable section
set_option autoImplicit false

/-- Apply the audited logarithmic estimate at both actual stationary
nodes throughout the tuning window, with the same quadratic clearance
and explicit physical source and root caps. -/
theorem eventually_c212_physical_saddle_szego_pair
    (t₀ M B : ℝ) (hM : 0 ≤ M) (hB : 0 < B) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (e lam : ℝ),
      let e₀ := tempoPhysicalEps q hq t₀
      |e-e₀| ≤ (M+1)*e₀^3 →
      |lam-(1+e₀*tempoA16CentralU e₀)| ≤ 10/(q:ℝ) →
      ∀ (S : TempoA16Saddle e lam) (z : ℂ),
        (7/16:ℝ)*‖z‖ ≤ ‖((B*e:ℝ):ℂ)‖ →
        z*tempoSaddleH S.a S.b S.u S.h S.R e (z^2) = ((B*e:ℝ):ℂ) →
        ∀ {d δ Lχ J : ℝ} {χ χ' : ℝ → ℝ},
          0 < d → 0 < δ → 0 ≤ Lχ → 144 ≤ d*δ →
          ContinuousOn χ (Icc (-S.b) S.b) →
          (∀ y ∈ Ioo (-S.b) S.b, S.a < χ y) →
          ContinuousOn χ' (Ioo (-S.b) S.b) →
          (∀ y ∈ Ioo (-S.b) S.b, |χ' y| ≤ Lχ) →
          (∀ y ∈ Icc (-S.b) S.b, δ ≤ ‖cartPoint (χ y) y‖ ∧
            -‖cartPoint (χ y) y‖/2 ≤ χ y) →
          let w := c18W S.a S.b z
          let r := B^2*e^2/4
          let E := szegoExponent S.a S.b χ χ' (firstModeLog d)
          let E₀ := szegoExponent S.a S.b χ χ' (fun v => (7/4:ℂ)*Complex.log v)
          ∀ x : ℂ, x=w ∨ x=conj w → ‖curvedRoot S.a S.b χ x‖ ≤ J →
            ‖E x-E₀ x‖ ≤ J*(55*(Lχ+1)/(d*δ*r)) := by
  filter_upwards [eventually_c211_physical_saddle_height_pair t₀ M B hM hB] with q H
  intro hq e lam e₀ hWin hRank S z hz hstat d δ Lχ J χ χ' hd hδ hLχ hlarge
    hcont hχ hc hder hsource w r E E₀ x hx hJ
  obtain ⟨hr,hw,hcw⟩ := H hq e lam hWin hRank S z hz hstat
  change 0 < r at hr
  change S.b+2*r ≤ |w.im| at hw
  change S.b+2*r ≤ |(conj w).im| at hcw
  have hg : S.b+r ≤ |x.im| := by
    rcases hx with hx|hx
    · rw [hx]
      linarith only [hr,hw]
    · rw [hx]
      linarith only [hr,hcw]
  exact (c54_szegoExponent_error S.b_pos hd hδ hLχ hr hlarge hcont hχ hc hder hsource hg).trans
    (mul_le_mul_of_nonneg_right hJ (by positivity))

end
end Nuttall.DeficitII
