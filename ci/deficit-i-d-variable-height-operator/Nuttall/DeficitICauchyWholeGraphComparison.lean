import Nuttall.DeficitICauchyArcGeometry
import Nuttall.DeficitICauchyNormalKernels

/-!
# Whole-graph comparison kernels

For graphs with height as parameter the imaginary part of the curved and
tangent denominators is the same height difference. Subtract the Cauchy
kernel in its signed complex form before taking norms. A separate
positive Poisson comparison controls variable tangential displacement
and depth when the physical depths are comparable to one common scale.
-/

noncomputable section

namespace Nuttall.DeficitI

/-- A reusable resolvent subtraction, valid off a zero height difference.
Both denominators retain their full complex signs. -/
theorem cauchyHeightKernel_remainder_le
    {u K V : ℝ} {p q v₀ v₁ : ℂ} (hu : u ≠ 0)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hp : |u| ≤ ‖p‖) (hq : |u| ≤ ‖q‖)
    (hv : ‖v₀‖ ≤ V) (hv' : ‖v₁-v₀‖ ≤ K * |u|) (hr : ‖q-p‖ ≤ K*u^2/2) :
    ‖v₁/p-v₀/q‖ ≤ K+V*K/2 := by
  have hu' : 0 < |u| := abs_pos.2 hu
  have hp' : 0 < ‖p‖ := hu'.trans_le hp
  have hq' : 0 < ‖q‖ := hu'.trans_le hq
  have hp₀ : p ≠ 0 := norm_pos_iff.mp hp'
  have hq₀ : q ≠ 0 := norm_pos_iff.mp hq'
  have hs : v₁/p-v₀/q = (v₁-v₀)/p+v₀*(q-p)/(p*q) := by
    field_simp [hp₀,hq₀] <;> ring
  have h₁ : ‖(v₁-v₀)/p‖ ≤ K := by
    rw [norm_div]
    exact (div_le_iff₀ hp').2 (hv'.trans (mul_le_mul_of_nonneg_left hp hK))
  have h₂ : ‖v₀*(q-p)/(p*q)‖ ≤ V*K/2 := by
    have hsq : |u| * |u| = u^2 := by rw [← pow_two, sq_abs]
    rw [norm_div,norm_mul,norm_mul]
    apply (div_le_iff₀ (mul_pos hp' hq')).2
    calc
      ‖v₀‖*‖q-p‖ ≤ V*(K*u^2/2) := mul_le_mul hv hr (norm_nonneg _) hV
      _ = (V*K/2)*(|u| * |u|) := by rw [hsq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hp hq (abs_nonneg _) (norm_nonneg _)) (by positivity)
  rw [hs]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- Literal real-height graphs. The target has height s and horizontal
distance d from the source graph at that height. Taylor data are those
of the true source graph; no relation between d and t-s is required.
At t=s, the subtraction is zero, including the totalized diagonal. -/
theorem cauchyHeightGraph_signedKernel_remainder_le
    {g g₁ : ℝ → ℝ} {s t d K V : ℝ}
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hv : ‖((g₁ s : ℝ) : ℂ)+Complex.I‖ ≤ V)
    (hv' : |g₁ t-g₁ s| ≤ K * |t-s|)
    (hr : |g t-g s-(t-s)*g₁ s| ≤ K*(t-s)^2/2) :
    let u := t-s
    let p : ℂ := ((g t-g s-d : ℝ) : ℂ)+(u : ℂ)*Complex.I
    let q : ℂ := ((u*g₁ s-d : ℝ) : ℂ)+(u : ℂ)*Complex.I
    let v₀ : ℂ := ((g₁ s : ℝ) : ℂ)+Complex.I
    let v₁ : ℂ := ((g₁ t : ℝ) : ℂ)+Complex.I
    ‖v₁/p-v₀/q‖ ≤ K+V*K/2 := by
  intro u p q v₀ v₁
  by_cases he : t = s
  · have hpq : p = q := by simp [p,q,u,he]
    have hvel : v₁ = v₀ := by simp [v₁,v₀,he]
    rw [hpq,hvel,sub_self,norm_zero]
    positivity
  have hp : p.im = u := by simp [p,Complex.add_im,Complex.mul_im]
  have hq : q.im = u := by simp [q,Complex.add_im,Complex.mul_im]
  have hlin : ‖v₁-v₀‖ ≤ K * |u| := by
    have H : v₁-v₀ = ((g₁ t-g₁ s : ℝ) : ℂ) := by
      simp only [v₁,v₀,Complex.ofReal_sub]
      ring
    rw [H,Complex.norm_real,Real.norm_eq_abs]
    exact hv'
  have hquad : ‖q-p‖ ≤ K*u^2/2 := by
    have H : q-p = ((-(g t-g s-u*g₁ s) : ℝ) : ℂ) := by
      simp only [q,p,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_mul]
      ring
    rw [H,Complex.norm_real,Real.norm_eq_abs,abs_neg]
    exact hr
  exact cauchyHeightKernel_remainder_le (sub_ne_zero.mpr he) hK hV
    (by simpa only [hp] using Complex.abs_im_le_norm p)
    (by simpa only [hq] using Complex.abs_im_le_norm q) hv hlin hquad

/-- Fixed-scale majorant for the existing normalized (half-mass) Poisson
kernel. It applies before any use of Fourier or Hardy-space theory. -/
theorem cauchyHeightGraph_variablePoisson_le_fixed
    {h ρ c C B x u : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hlo : c*ρ ≤ h) (hhi : h ≤ C*ρ) (hx : |x| ≤ B*h) :
    cauchyNormalPoisson h (u-x) ≤
      C*(2+(2*(B*C)^2+1)/(c^2))*cauchyNormalPoisson ρ u := by
  let A := (2*(B*C)^2+1)/(c^2)
  have hh : 0 < h := (mul_pos hc hρ).trans_le hlo
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hxB : |x| ≤ (B*C)*ρ := calc
    _ ≤ B*h := hx
    _ ≤ B*(C*ρ) := mul_le_mul_of_nonneg_left hhi hB
    _ = _ := by ring
  have hxB₀ : 0 ≤ (B*C)*ρ := mul_nonneg (mul_nonneg hB hC) hρ.le
  have hxsq : x^2 ≤ ((B*C)*ρ)^2 := by
    have H := (sq_le_sq₀ (abs_nonneg x) hxB₀).2 hxB
    rwa [sq_abs] at H
  have hlsq : (c*ρ)^2 ≤ h^2 := (sq_le_sq₀ (mul_nonneg hc.le hρ.le) hh.le).2 hlo
  have hgeom : u^2 ≤ 2*(u-x)^2+2*x^2 := by
    nlinarith only [sq_nonneg (u-2*x)]
  have hcoef : (2*(B*C)^2+1)*ρ^2 ≤ A*h^2 := calc
    _ = A*(c*ρ)^2 := by
      dsimp only [A]
      field_simp [hc.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlsq hA
  have hDx : 2*x^2+ρ^2 ≤ A*h^2 := calc
    _ ≤ 2*((B*C)*ρ)^2+ρ^2 := by linarith only [hxsq]
    _ = (2*(B*C)^2+1)*ρ^2 := by ring
    _ ≤ _ := hcoef
  have hD : u^2+ρ^2 ≤ (2+A)*((u-x)^2+h^2) := calc
    _ ≤ 2*(u-x)^2+A*h^2 := by linarith only [hgeom,hDx]
    _ ≤ _ := by
      nlinarith only [mul_nonneg hA (sq_nonneg (u-x)),
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg h)]
  have hπ : 0 < 2*Real.pi := by positivity
  have hP : 0 < 2*Real.pi*((u-x)^2+h^2) := by positivity
  have hQ : 0 < 2*Real.pi*(u^2+ρ^2) := by positivity
  change h/(2*Real.pi*((u-x)^2+h^2)) ≤
    C*(2+A)*(ρ/(2*Real.pi*(u^2+ρ^2)))
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hP hQ).2
  calc
    h*(2*Real.pi*(u^2+ρ^2)) ≤ (C*ρ)*(2*Real.pi*(u^2+ρ^2)) :=
      mul_le_mul_of_nonneg_right hhi hQ.le
    _ ≤ (C*ρ)*(2*Real.pi*((2+A)*((u-x)^2+h^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hπ.le) (mul_nonneg hC hρ.le)
    _ = _ := by ring

end Nuttall.DeficitI
