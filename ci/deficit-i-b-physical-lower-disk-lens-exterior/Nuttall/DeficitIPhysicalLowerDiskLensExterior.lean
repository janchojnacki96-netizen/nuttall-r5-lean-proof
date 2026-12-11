import Nuttall.DeficitIPhysicalUpperDiskLensExterior
import Nuttall.DeficitILowerEndpointGraph
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Filter Metric Set TruncatedDeformation LowerEndpointGraph
open scoped ComplexConjugate Topology
noncomputable section

/-- In lower chart coordinates the two signed lens sectors are the
reflections of the upper ones. The physical cut orientation is then
restored, so the original labels are preserved under reflection. -/
def physicalLowerDiskLensRegion (l : ℂ) : Option Bool :=
  physicalUpperDiskLensRegion (conj l)

theorem physicalLowerDiskLensRegion_eq_none_of_re_pos {l : ℂ}
    (hl : 0 < l.re) : physicalLowerDiskLensRegion l = none := by
  apply physicalUpperDiskLensRegion_eq_none_of_re_pos
  simpa only [Complex.conj_re] using hl

/-- A single physical ball on each side of the regular lower vertical
is in the exterior of the original lens. This concerns S itself, not
the auxiliary-to-actual exit correction of P. -/
theorem physicalLowerDiskLens_regular_exterior_ball
    {a b t d : ℝ} {Ll : ℂ → ℂ} (ht : 0 < t) (hd : 128 < d*a)
    (hL : ContinuousAt Ll (cartPoint a (-b-t)-cartPoint a (-b)))
    (hRe : 0 < (Ll (cartPoint a (-b-t)-cartPoint a (-b))).re) :
    ∃ δ > 0, ∀ z ∈ ball (cartPoint a (-b-t)) δ,
      z.im < -b ∧ 128 < d*z.re ∧
        physicalLowerDiskLensRegion (Ll (z-cartPoint a (-b))) = none := by
  let B := cartPoint a (-b)
  let z₀ := cartPoint a (-b-t)
  let chart := fun z : ℂ => Ll (z-B)
  have htrans : ContinuousAt (fun z : ℂ => z-B) z₀ :=
    continuousAt_id.sub continuousAt_const
  have hT₁ : Tendsto (fun z : ℂ => z-B) (𝓝 z₀) (𝓝 (z₀-B)) := htrans
  have hT₂ : Tendsto Ll (𝓝 (z₀-B)) (𝓝 (Ll (z₀-B))) := hL
  have hChart : ContinuousAt chart z₀ := by
    change Tendsto (Ll ∘ (fun z : ℂ => z-B)) (𝓝 z₀) (𝓝 (Ll (z₀-B)))
    exact hT₂.comp hT₁
  have hCRe : ContinuousAt (fun z => (chart z).re) z₀ :=
    Complex.continuous_re.continuousAt.comp hChart
  have hright : ∀ᶠ z in 𝓝 z₀, 0 < (chart z).re :=
    continuousAt_const.eventually_lt hCRe hRe
  have hbelow : ∀ᶠ z in 𝓝 z₀, z.im < -b := by
    have hm : z₀.im < -b := by dsimp only [z₀]; rw [cartPoint_im]; linarith only [ht]
    exact Complex.continuous_im.continuousAt.eventually_lt continuousAt_const hm
  have hM : ContinuousAt (fun z : ℂ => d*z.re) z₀ :=
    continuousAt_const.mul Complex.continuous_re.continuousAt
  have hclear : ∀ᶠ z in 𝓝 z₀, 128 < d*z.re := by
    have H : 128 < d*z₀.re := by simpa only [z₀,cartPoint_re] using hd
    exact continuousAt_const.eventually_lt hM H
  have hAll : ∀ᶠ z in 𝓝 z₀, z.im < -b ∧ 128 < d*z.re ∧
      physicalLowerDiskLensRegion (chart z) = none := by
    filter_upwards [hbelow,hclear,hright] with z hz hc hl
    exact ⟨hz,hc,physicalLowerDiskLensRegion_eq_none_of_re_pos hl⟩
  exact Metric.eventually_nhds_iff_ball.mp hAll

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalLowerDiskLensRegion_eq_none_of_re_pos
#print axioms Nuttall.DeficitI.physicalLowerDiskLens_regular_exterior_ball
