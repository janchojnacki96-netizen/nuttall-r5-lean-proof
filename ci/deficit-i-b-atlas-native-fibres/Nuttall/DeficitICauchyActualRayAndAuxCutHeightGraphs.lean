import Nuttall.DeficitICauchyDirectedStoppedContour
import Nuttall.DeficitICurvedRoot

namespace Nuttall.DeficitI
open Complex Set CurvedRoot TruncatedDeformation
noncomputable section

/-- The two true outward native rays are literal vertical graphs.
Their endpoint level is im A ± ρ, not im A, so the fixed event
height list must use the actual circle-to-ray attachments. -/
theorem d8_actual_outward_ray_height_graph
    (E : Bool→CauchyLensEndpointAssemblyData) (tip : Bool)
    (hDir : (E tip).o=(if tip then I else -I)) :
    let A := (E tip).chart.tip
    let ρ := (E tip).ρ
    (E tip).outRay '' Ici (0:ℝ)=
      {z : ℂ | z.re=A.re ∧ if tip then A.im+ρ≤z.im else z.im≤A.im-ρ} := by
  intro A ρ
  have hRay (t : ℝ) : (E tip).outRay t = A+(((ρ+t:ℝ):ℂ))*(if tip then I else -I) := by
    simp only [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hDir,A,ρ]
    ring
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht₀ : 0≤t := ht
    change ((E tip).outRay t).re=A.re ∧
      if tip then A.im+ρ≤((E tip).outRay t).im else ((E tip).outRay t).im≤A.im-ρ
    rw [hRay]
    cases tip <;> simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;>
      linarith only [ht₀]
  · intro hz
    cases tip
    · have hZ : z.re=A.re ∧ z.im≤A.im-ρ := hz
      let t := A.im-ρ-z.im
      refine ⟨t,(by change 0≤t; dsimp [t]; linarith only [hZ.2]),?_⟩
      rw [hRay]
      apply Complex.ext
      · simpa [Complex.mul_re,Complex.add_re] using hZ.1.symm
      · simp [t,Complex.mul_im,Complex.add_im]
        <;> ring
    · have hZ : z.re=A.re ∧ A.im+ρ≤z.im := hz
      let t := z.im-A.im-ρ
      refine ⟨t,(by change 0≤t; dsimp [t]; linarith only [hZ.2]),?_⟩
      rw [hRay]
      apply Complex.ext
      · simpa [Complex.mul_re,Complex.add_re] using hZ.1.symm
      · simp [t,Complex.mul_im,Complex.add_im]
        <;> ring

/-- The removed K is exactly one true native-height graph, including
its original endpoints. It is never added to the D matrix index. -/
theorem d8_actual_aux_K_eq_height_graph (b : ℝ) (χ : ℝ→ℝ) :
    curvedCut b χ = (fun y : ℝ => cartPoint (χ y) y) '' Icc (-b) b := by
  ext z
  constructor
  · intro hz
    refine ⟨z.im,hz.1,?_⟩
    exact Complex.ext ((cartPoint_re _ _).trans hz.2.symm) (cartPoint_im _ _)
  · rintro ⟨y,hy,rfl⟩
    exact ⟨by simpa only [cartPoint_im] using hy,by simp only [cartPoint_re,cartPoint_im]⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8_actual_outward_ray_height_graph
#print axioms Nuttall.DeficitI.d8_actual_aux_K_eq_height_graph
