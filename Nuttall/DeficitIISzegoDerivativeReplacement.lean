import Nuttall.DeficitIIFirstModeSzegoReplacement
import Nuttall.DeficitIIFirstModeCDKernelDiskError

namespace Nuttall.DeficitII
open Complex Metric Set MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound SzegoRegularizedTrace
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4200000 in
/-- Derivative of the literal F-to-model Szegő exponent error at a
shifted saddle. The entire Cauchy disk is on its original exterior
wing; a single radius is lost, without replacing the saddle point. -/
theorem c202_szegoExponent_derivative_error_on_shifted_disk
    {a b d δ L r M : ℝ} {χ χ' : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b) (hd : 0 < d) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hr : 0 < r) (hM : 0 ≤ M) (hlarge : 144 ≤ d*δ)
    (hcont : ContinuousOn χ (Icc (-b) b))
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hder : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hsource : ∀ y ∈ Icc (-b) b, δ ≤ ‖cartPoint (χ y) y‖ ∧
      -‖cartPoint (χ y) y‖/2 ≤ χ y)
    (hgap : b+2*r ≤ |w.im|)
    (hroot : ∀ z ∈ sphere w r, ‖curvedRoot a b χ z‖ ≤ M) :
    let E := szegoExponent a b χ χ' (firstModeLog d)
    let E₀ := szegoExponent a b χ χ' (fun v => (7/4:ℂ)*Complex.log v)
    DiffContOnCl ℂ E (ball w r) →
    DiffContOnCl ℂ E₀ (ball w r) →
    ‖deriv E w-deriv E₀ w‖ ≤ M*(55*(L+1)/(d*δ*r^2)) := by
  intro E E₀ hE hE₀
  let C := 55*(L+1)/(d*δ*r)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbd (z : ℂ) (hz : z∈sphere w r) : ‖E z-E₀ z‖ ≤ M*C := by
    have hz' : ‖z-w‖ = r := by simpa only [mem_sphere,dist_eq_norm] using hz
    have him : |z.im-w.im| ≤ r := by
      simpa only [Complex.sub_im,hz'] using Complex.abs_im_le_norm (z-w)
    have hgap' : b+r ≤ |z.im| := by
      have hh := abs_add_le z.im (w.im-z.im)
      rw [show z.im+(w.im-z.im)=w.im by ring,abs_sub_comm w.im z.im] at hh
      linarith only [hgap,hh,him]
    exact (c54_szegoExponent_error hb hd hδ hL hr hlarge hcont hχ hc hder hsource hgap').trans
      (mul_le_mul_of_nonneg_right (hroot z hz) hC)
  have hD := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hE.sub hE₀) hbd
  have hEc := hE.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hE₀c := hE₀.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  rw [deriv_sub hEc hE₀c] at hD
  exact hD.trans_eq (by unfold C; field_simp [hd.ne',hδ.ne',hr.ne'] <;> ring)

end
end Nuttall.DeficitII
