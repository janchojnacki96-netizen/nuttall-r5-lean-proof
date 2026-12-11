import Nuttall.DeficitIPhysicalUpperPolarWedgeCoverage
import Nuttall.DeficitIPhysicalUpperRegularNeighborhoodCoverage

/-! Pull the genuine same-radius Airy wedge back to a whole physical
neighborhood of one regular point on the true upward vertical. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set
open scoped Topology
noncomputable section

theorem physical_upper_true_wedge_pullback_eq_west
    {A w₀ : ℂ} {L : ℂ → ℂ} {r s dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    {a t₀ : ℝ} {g : ℝ → ℂ}
    (hl : g t₀ ∈ ball (0:ℂ) s) (hRe : 0 < (g t₀).re) (hIm : (g t₀).im < 0)
    (hVert : D.Z (g t₀)=w₀) (hL : ContinuousAt L (w₀-A))
    (hG : 0 < (D.Z₁ (g t₀)*g t₀).im)
    (hActual : ∀ᶠ t in 𝓝 t₀, ContinuousAt g t ∧ (D.Z (g t)).re=a ∧
      ∃ c > 0, HasDerivAt (fun v => Complex.normSq (g v)) c t) :
    let chart := fun w => L (w-A)
    ∃ tL tR : ℝ, t₀ ∈ Ioo tL tR ∧
      ∀ᶠ w in 𝓝 w₀,
        0 < (chart w).re ∧ (chart w).im < 0 ∧ D.Z (chart w)=w ∧
        ((∃ t ∈ Ioo tL tR, Complex.normSq (g t)=Complex.normSq (chart w) ∧
          (g t).arg < (chart w).arg ∧ (chart w).arg < 0) ↔ w.re < a) := by
  intro chart
  obtain ⟨hCov,hChart⟩ :=
    physical_upper_inverse_covers_regular_lowerRight_neighborhood D hl hRe hIm hVert hL
  obtain ⟨tL,tR,ht,hPolar⟩ := physical_upper_polar_wedge_eq_west_near D hl hRe hIm hG hActual
  have hPull := hChart.eventually hPolar
  refine ⟨tL,tR,ht,?_⟩
  filter_upwards [hCov,hPull] with w hw hp
  obtain ⟨hwA,hwM,hwR,hwI,hwZ⟩ := hw
  obtain ⟨⟨t,ht,huniq⟩,hRule⟩ := hp
  refine ⟨hwR,hwI,hwZ,?_⟩
  constructor
  · rintro ⟨t',ht',hEq',hAngle⟩
    have H := (hRule t' ht' hEq').1 hAngle
    simpa only [hwZ] using H
  · intro hWest
    have H : (D.Z (chart w)).re < a := by rw [hwZ]; exact hWest
    exact ⟨t,ht.1,ht.2,(hRule t ht.1 ht.2).2 H⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_true_wedge_pullback_eq_west
