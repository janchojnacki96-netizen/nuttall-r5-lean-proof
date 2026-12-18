import Nuttall.DeficitICauchyLensEndpointAssembly
import Nuttall.DeficitIActualAiryLensDirectionCube

namespace Nuttall.DeficitI
open Complex Set Metric Filter
open scoped Topology ComplexConjugate
noncomputable section

/-- Transfer an arbitrarily near upper nonhorizontal seed to the lower
physical collar, using the exact local inverse Schwarz identity and the
conjugate model direction. This does not require equal radii. -/
theorem actual_lower_oblique_collar_height_seed_of_reflection
    (Eplus Eminus : CauchyLensEndpointAssemblyData) (kplus kminus : Bool)
    (hRp : 0 < Eplus.chart.R) (hRm : 0 < Eminus.chart.R)
    (hSide : (Eminus.collar kminus).side = !(Eplus.collar kplus).side)
    (hReflection : ∀ᶠ z in 𝓝 (0:ℂ), Eminus.chart.Z z = conj (Eplus.chart.Z (conj z)))
    (hSeed : ∀ δ > (0:ℝ), ∃ r : ℝ, r∈Ioo (-Eplus.chart.R) Eplus.chart.R ∧ |r|<δ ∧
      (Eplus.chart.velocity (Eplus.collar kplus).side r).im≠0) :
    ∃ r : ℝ, r∈Ioo (-Eminus.chart.R) Eminus.chart.R ∧
      (Eminus.chart.velocity (Eminus.collar kminus).side r).im≠0 := by
  let C := Eplus.chart
  let D := Eminus.chart
  let s := (Eplus.collar kplus).side
  let t := (Eminus.collar kminus).side
  let V := cauchyAiryLensDirection s
  let W := cauchyAiryLensDirection t
  let HP := fun r : ℝ => (C.point s r).im
  let HM := fun r : ℝ => (D.point t r).im
  have hW : conj W = V := by
    change conj (cauchyAiryLensDirection ((Eminus.collar kminus).side)) =
      cauchyAiryLensDirection ((Eplus.collar kplus).side)
    rw [hSide,actual_airy_lens_direction_conj]
    simp
  obtain ⟨e,he,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hReflection
  let δ := min e D.R
  have hδ : 0 < δ := lt_min he hRm
  obtain ⟨r,hr,hrB,hNonzero⟩ := hSeed δ hδ
  have hrM : r ∈ Ioo (-D.R) D.R :=
    abs_lt.mp (hrB.trans_le (min_le_right e D.R))
  have hOpenLine (C₀ : CauchyLensEndpointChart) (side : Bool) (r₀ : ℝ)
      (hr₀ : r₀ ∈ Ioo (-C₀.R) C₀.R) :
      HasDerivAt (fun r : ℝ => (C₀.point side r).im) (C₀.velocity side r₀).im r₀ := by
    let v := cauchyAiryLensDirection side
    have hDom : v*(r₀:ℂ)∈closedBall (0:ℂ) C₀.R := by
      rw [mem_closedBall,dist_zero_right,norm_mul,cauchyAiryLensDirection_unit,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
      exact (abs_lt.mpr hr₀).le
    have hLin : HasDerivAt (fun x : ℝ => v*(x:ℂ)) v r₀ := by
      have he : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 r₀ := by
        exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      simpa only [mul_one] using he.const_mul v
    have h := (C₀.deriv _ hDom).scomp r₀ hLin
    have hp : HasDerivAt (C₀.point side) (C₀.velocity side r₀) r₀ := by
      change HasDerivAt (C₀.Z ∘ (fun x : ℝ => v*(x:ℂ))) (C₀.W (v*(r₀:ℂ))*v) r₀
      have he : v • C₀.W (v*(r₀:ℂ)) = C₀.W (v*(r₀:ℂ))*v := by rw [smul_eq_mul,mul_comm]
      rwa [he] at h
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt r₀ hp
  have hEq : HM =ᶠ[𝓝 r] fun x => -HP x := by
    have hBallR : r∈ball (0:ℝ) e := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs]
      exact hrB.trans_le (min_le_left e D.R)
    filter_upwards [isOpen_ball.mem_nhds hBallR] with x hx
    have hxC : W*(x:ℂ)∈ball (0:ℂ) e := by
      rw [mem_ball,dist_zero_right,norm_mul,cauchyAiryLensDirection_unit,one_mul,
        Complex.norm_real]
      rwa [mem_ball,dist_zero_right] at hx
    have heq := hBall _ hxC
    have ht : conj (W*(x:ℂ))=V*(x:ℂ) := by simp only [map_mul,hW,Complex.conj_ofReal]
    rw [ht] at heq
    change (D.Z (W*(x:ℂ))).im = -(C.Z (V*(x:ℂ))).im
    rw [heq,Complex.conj_im]
  have hp : HasDerivAt HP (C.velocity s r).im r := hOpenLine C s r hr
  have hm : HasDerivAt HM (D.velocity t r).im r := hOpenLine D t r hrM
  have hneg : HasDerivAt (fun x => -HP x) (-(C.velocity s r).im) r := by
    exact hp.neg
  have hDer := hm.unique (hneg.congr_of_eventuallyEq hEq)
  refine ⟨r,hrM,?_⟩
  intro hz
  apply hNonzero
  change (D.velocity t r).im=0 at hz
  rw [hz] at hDer
  linarith only [hDer]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_lower_oblique_collar_height_seed_of_reflection
