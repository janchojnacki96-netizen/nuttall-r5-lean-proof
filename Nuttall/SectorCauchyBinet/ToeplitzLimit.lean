import Nuttall.SectorCauchyBinet.LowerBound
import Nuttall.MomentSectorToeplitzLimit

namespace Nuttall

open scoped Topology
open Filter Matrix

/-- A stationary positive path passes to the limit of finite Toeplitz
products. Analytic identification of the limiting coefficients with
the actual xi coefficients remains an explicit input. -/
theorem sectorToeplitzMinor_pos_of_stationary_factor_path {n m : ℕ}
    (M : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k (row col : Fin n → Fin m), StrictMono row → StrictMono col →
      0 ≤ ((M k).submatrix row col).det)
    (path : ℕ → Fin n → Fin m) (hp : ∀ k, StrictMono (path k)) (K : ℕ)
    (hstay : ∀ k ≥ K, path k = path K)
    (hone : ∀ k ≥ K, ((M k).submatrix (path K) (path K)).det = 1)
    (hstart : ∀ k < K, 0 < ((M k).submatrix (path k) (path (k+1))).det)
    (a : ℕ → ℕ → ℝ) (aLimit : ℕ → ℝ)
    (hfactor : ∀ k, sectorMatrixPrefix M k = upperToeplitz m (a k))
    (hlim : ∀ j, Tendsto (fun k => a k j) atTop (𝓝 (aLimit j))) :
    0 < ((upperToeplitz m aLimit).submatrix (path 0) (path K)).det := by
  obtain ⟨c,hc,H⟩ := sectorMatrixPrefix_det_uniform_of_stationary_path
    M hM path hp K hstay hone hstart
  apply sectorToeplitzMinor_pos_of_uniform_bound hc hlim
  filter_upwards [eventually_ge_atTop K] with k hk
  simpa only [hfactor k] using H k hk

#print axioms sectorToeplitzMinor_pos_of_stationary_factor_path

end Nuttall
