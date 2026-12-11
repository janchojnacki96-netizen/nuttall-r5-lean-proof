import Nuttall.DeficitIPhysicalY2RegularCutFullBankExtensions
import Nuttall.DeficitIPhysicalMomentSourceGeometry
import Nuttall.DeficitICurvedQuarterRoot

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation CurvedQuarterRoot CurvedRoot
open scoped Topology Matrix
noncomputable section

/-- At the actual regular K source, the two ordinary filters generated
by the physical curved-root charts avoid the ENTIRE original Mellin
source. Both extensions therefore transfer to the literal Y₂. -/
theorem actual_K_ordinary_literal_Y2_of_full_extensions
    {a b y : ℝ} {χ χ' : ℝ→ℝ} {P : Polynomial ℂ} {ω E C : ℂ→ℂ} {V : Set ℂ}
    (hEnds : χ (-b)=a ∧ χ b=a) (hV : IsOpen V)
    (hk : cartPoint (χ y) y∈V)
    (hP : AnalyticOnNhd ℂ E V)
    (hM : AnalyticOnNhd ℂ (fun w => E w-P.eval w*ω w) V)
    (hC : AnalyticOnNhd ℂ C V) :
    let k := cartPoint (χ y) y
    let Y := fun w : ℂ => (2*(Real.pi:ℂ)*I)⁻¹*(∫ z,
      physicalMomentDensity a b χ χ' P ω z/(physicalMomentPoint a b χ z-w))
    (∀ w∈V, w.re<χ w.im → w∉range (physicalMomentPoint a b χ) →
      Y w=E w+C w) →
    (∀ w∈V, χ w.im<w.re → w∉range (physicalMomentPoint a b χ) →
      Y w=(E w-P.eval w*ω w)+C w) →
    Tendsto Y (𝓝[betweenCuts a b χ] k) (𝓝 (E k+C k)) ∧
    Tendsto Y (𝓝[rightPatch a b χ] k) (𝓝 ((E k-P.eval k*ω k)+C k)) := by
  intro k Y hWest hEast
  have hOff (w : ℂ) (ha : a<w.re) (hχ : w.re≠χ w.im) :
      w∉range (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq hEnds]
    rintro (hc | hr)
    · exact hχ hc.2
    · exact ha.ne' hr.1
  have hVw : V∈𝓝[betweenCuts a b χ] k :=
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hk)
  have hVe : V∈𝓝[rightPatch a b χ] k :=
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hk)
  constructor
  · have hLim : Tendsto (fun w => E w+C w) (𝓝[betweenCuts a b χ] k) (𝓝 (E k+C k)) :=
      ((hP k hk).continuousAt.add (hC k hk).continuousAt).continuousWithinAt.tendsto
    apply hLim.congr'
    filter_upwards [hVw,self_mem_nhdsWithin (s:=betweenCuts a b χ) (a:=k)] with w hw hb
    exact (hWest w hw hb.2.2 (hOff w hb.2.1 hb.2.2.ne)).symm
  · have hLim : Tendsto (fun w => (E w-P.eval w*ω w)+C w)
        (𝓝[rightPatch a b χ] k) (𝓝 ((E k-P.eval k*ω k)+C k)) :=
      ((hM k hk).continuousAt.add (hC k hk).continuousAt).continuousWithinAt.tendsto
    apply hLim.congr'
    filter_upwards [hVe,self_mem_nhdsWithin (s:=rightPatch a b χ) (a:=k)] with w hw hb
    exact (hEast w hw hb.2.2 (hOff w hb.2.1 hb.2.2.ne')).symm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_K_ordinary_literal_Y2_of_full_extensions
