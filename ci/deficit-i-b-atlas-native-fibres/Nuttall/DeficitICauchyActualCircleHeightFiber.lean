import Nuttall.DeficitICauchyDirectedStoppedContour
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Nuttall.DeficitI
open Complex Set
noncomputable section

/-- The literal west/east abscissa functions of the physical circle
used in the D stopped carrier. -/
def d8StoppedCircleHeightGraph (A : ℂ) (ρ : ℝ) (east : Bool) (y : ℝ) : ℝ :=
  A.re + if east then Real.sqrt (ρ^2-(y-A.im)^2)
    else -Real.sqrt (ρ^2-(y-A.im)^2)

private theorem d8_stopped_circle_height_radicand_pos
    {A : ℂ} {ρ y : ℝ} (hy : y∈Ioo (A.im-ρ) (A.im+ρ)) :
    0<ρ^2-(y-A.im)^2 := by
  have h1 : 0<ρ-(y-A.im) := by linarith only [hy.2]
  have h2 : 0<ρ+(y-A.im) := by linarith only [hy.1]
  nlinarith only [mul_pos h1 h2]

/-- On a genuine horizontal band of the very same D circle, there
are precisely two graphs and their order is strict. The two
tangent heights themselves must be exceptional heights. -/
theorem d8_stopped_circle_height_fiber
    (E : Bool→CauchyLensEndpointAssemblyData) (tip : Bool) {y : ℝ}
    (hy : y∈Ioo ((E tip).chart.tip.im-(E tip).ρ) ((E tip).chart.tip.im+(E tip).ρ)) :
    let A := (E tip).chart.tip
    let ρ := (E tip).ρ
    {z : ℂ | ‖z-A‖=ρ ∧ z.im=y} =
      {(d8StoppedCircleHeightGraph A ρ false y : ℂ)+(y:ℂ)*I,
       (d8StoppedCircleHeightGraph A ρ true y : ℂ)+(y:ℂ)*I} ∧
    d8StoppedCircleHeightGraph A ρ false y<d8StoppedCircleHeightGraph A ρ true y := by
  intro A ρ
  let s := Real.sqrt (ρ^2-(y-A.im)^2)
  have hs : 0<s := Real.sqrt_pos.mpr (d8_stopped_circle_height_radicand_pos hy)
  have hs2 : s^2=ρ^2-(y-A.im)^2 :=
    Real.sq_sqrt (d8_stopped_circle_height_radicand_pos hy).le
  have hρ : 0≤ρ := (E tip).ρ_pos.le
  constructor
  · ext z
    constructor
    · intro hz
      change ‖z-A‖=ρ ∧ z.im=y at hz
      have H := congrArg (fun x : ℝ => x^2) hz.1
      rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hz.2] at H
      have hb : ((z.re-A.re)-s)*((z.re-A.re)+s)=0 := by
        nlinarith only [H,hs2]
      rcases mul_eq_zero.mp hb with hEast|hWest
      · right
        apply Set.mem_singleton_iff.mpr
        apply Complex.ext
        · simp only [d8StoppedCircleHeightGraph,ite_true,Complex.add_re,Complex.ofReal_re,
            Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
          change z.re=A.re+s
          linarith only [hEast]
        · simpa [Complex.mul_im] using hz.2
      · left
        apply Complex.ext
        · simp only [d8StoppedCircleHeightGraph,Bool.false_eq_true,ite_false,Complex.add_re,
            Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
            mul_zero,zero_mul,sub_zero,add_zero]
          change z.re=A.re+(-s)
          linarith only [hWest]
        · simpa [Complex.mul_im] using hz.2
    · have here (east : Bool) :
          let z := (d8StoppedCircleHeightGraph A ρ east y : ℂ)+(y:ℂ)*I
          ‖z-A‖=ρ ∧ z.im=y := by
        intro z
        have hzI : z.im=y := by simp [z,Complex.mul_im]
        have hzR : z.re=d8StoppedCircleHeightGraph A ρ east y := by simp [z,Complex.mul_re]
        refine ⟨?_,hzI⟩
        rw [Complex.norm_eq_sqrt_sq_add_sq,Complex.sub_re,Complex.sub_im,hzR,hzI]
        have hEq : (d8StoppedCircleHeightGraph A ρ east y-A.re)^2+(y-A.im)^2=ρ^2 := by
          cases east <;> simp only [d8StoppedCircleHeightGraph,Bool.false_eq_true,ite_false,ite_true,
            add_sub_cancel_left,neg_sq] <;> change s^2+(y-A.im)^2=ρ^2 <;> linarith only [hs2]
        rw [hEq,Real.sqrt_sq hρ]
      rintro (h|h)
      · rw [h]
        exact here false
      · rw [Set.mem_singleton_iff.mp h]
        exact here true
  · change A.re+(-s)<A.re+s
    linarith only [hs]

/-- Both true circle branches are C² on every strict height band,
even though their derivatives need not extend to tangent heights. -/
theorem d8_stopped_circle_height_graph_contDiffOn (A : ℂ) (ρ : ℝ) (east : Bool) :
    ContDiffOn ℝ 2 (d8StoppedCircleHeightGraph A ρ east) (Ioo (A.im-ρ) (A.im+ρ)) := by
  intro y hy
  have hp : ContDiffAt ℝ 2 (fun t : ℝ => ρ^2-(t-A.im)^2) y := by fun_prop
  have hh := (Real.contDiffAt_sqrt (d8_stopped_circle_height_radicand_pos hy).ne').comp y hp
  cases east
  · exact (contDiffAt_const.add hh.neg).contDiffWithinAt
  · exact (contDiffAt_const.add hh).contDiffWithinAt

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8_stopped_circle_height_fiber
#print axioms Nuttall.DeficitI.d8_stopped_circle_height_graph_contDiffOn
