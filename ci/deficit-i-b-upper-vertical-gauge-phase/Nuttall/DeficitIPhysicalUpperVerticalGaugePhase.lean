import Nuttall.DeficitIPhysicalUpperVerticalGSum
import Nuttall.DeficitIPhysicalPhaseExteriorRay

/-! Instantiates the exact upper G sum on the actual exterior-root
vertical. No unidentified logarithm branches enter the gauge exponent. -/
namespace Nuttall.DeficitI
open Complex VerticalRoot LowerEndpointGraph PhysicalPhaseAdapter LocalGDerivative
noncomputable section

theorem upperVertical_actual_root_radii
    {a b u h t : ℝ} (hu : 0 < u) (hb : 0 < b) (ht : 0 ≤ t)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) :
    let w := exteriorPhaseRayPoint a b 1 t
    let T := exteriorPhaseRoot a b 1 w
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r*s=h/u ∧
      rootSheet a u w T = (r:ℂ)*(-I) ∧ rootSheet a u w (-T) = (s:ℂ)*(-I) ∧
      (1+(r:ℂ)*I)*(1+(s:ℂ)*I)=w/(u:ℂ) ∧
      (u:ℂ)*((r:ℂ)*(-I)+(s:ℂ)*(-I))=(a:ℂ)-w ∧ w ≠ 0 := by
  intro w T
  let c := Real.sqrt (t*(2*b+t))
  let r := (b+t-c)/(2*u)
  let s := (b+t+c)/(2*u)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : c^2 = t*(2*b+t) := Real.sq_sqrt (by positivity)
  have hct : c < b+t := by
    by_contra! H
    have hbT : 0 < b+t := by linarith
    have H' := mul_self_le_mul_self hbT.le H
    nlinarith
  have hr : 0 < r := div_pos (sub_pos.mpr hct) (by positivity)
  have hs : 0 < s := div_pos (by linarith) (by positivity)
  have hp : r*s = h/u := by
    dsimp only [r,s]
    field_simp [hu.ne']
    nlinarith
  have hsum : (r+s)*u = b+t := by
    dsimp only [r,s]
    field_simp [hu.ne'] <;> ring
  have hw : w = (a:ℂ)+((b+t:ℝ):ℂ)*I := by
    simp [w,exteriorPhaseRayPoint]
  have hT : T = I*(c:ℂ) := by
    simpa [T,w,c] using
      (exteriorPhaseRoot_ray (a:=a) (σ:=1) (Or.inl rfl) hb ht)
  have h₂ : (2:ℂ)*(u:ℂ) = ((2*u:ℝ):ℂ) := by push_cast; ring
  have hr' : rootSheet a u w T = (r:ℂ)*(-I) := by
    rw [hT,hw]
    unfold rootSheet
    rw [h₂]
    apply Complex.ext <;>
      simp [r, Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.add_im,
        Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re] <;> ring
  have hs' : rootSheet a u w (-T) = (s:ℂ)*(-I) := by
    rw [hT,hw]
    unfold rootSheet
    rw [h₂]
    apply Complex.ext <;>
      simp [s, Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.add_im,
        Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re] <;> ring
  have hP : (1+(r:ℂ)*I)*(1+(s:ℂ)*I)=w/(u:ℂ) := by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hu.ne')).mpr
    have hpu : (r*s)*u = h := by rw [hp,div_mul_cancel₀ _ hu.ne']
    rw [hw]
    apply Complex.ext
    · simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
      linarith [hpu,show (1-r*s)*u = u-(r*s)*u by ring]
    · simpa [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] using hsum
  have hS : (u:ℂ)*((r:ℂ)*(-I)+(s:ℂ)*(-I))=(a:ℂ)-w := by
    rw [hw]
    apply Complex.ext
    · simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    · simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_im]
      linarith [show u*(-r + -s) = -((r+s)*u) by ring]
  have hw₀ : w ≠ 0 := by
    intro E
    have H := congrArg Complex.im (hw.symm.trans E)
    simp [Complex.mul_im] at H
    linarith
  exact ⟨r,s,hr,hs,hp,hr',hs',hP,hS,hw₀⟩

theorem upperVertical_actual_gauge_phase
    {a b u h R lam eps C t Q : ℝ}
    (hu : 0 < u) (hh : 0 < h) (hb : 0 < b) (ht : 0 ≤ t)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hR : 2/R = 1+eps*(Real.log u+1-C)) :
    let w := exteriorPhaseRayPoint a b 1 t
    let T := exteriorPhaseRoot a b 1 w
    let G := localG u h R lam eps w (rootSheet a u w T)
    let ell := upperVerticalGConstant a u h R lam eps
    Complex.exp (-(Q:ℂ)*upperVerticalPotential C eps w) *
      Complex.exp (2*(Q:ℂ)*(G-ell/2)) =
      Complex.exp ((Q:ℂ)*exteriorPhysicalPhase a b u h R lam eps 1 w) := by
  intro w T G ell
  obtain ⟨r,s,hr,hs,hp,hp',hq',hprod,hsum,hw⟩ :=
    upperVertical_actual_root_radii hu hb ht ha hb₂
  have hsumG : G+localG u h R lam eps w (rootSheet a u w (-T)) =
      upperVerticalPotential C eps w+ell := by
    dsimp only [G]
    rw [show rootSheet a u w T = (r:ℂ)*(-I) from hp',
      show rootSheet a u w (-T) = (s:ℂ)*(-I) from hq']
    exact upperVertical_G_sum hu hh hr hs hp hprod hsum hw hR
  rw [← Complex.exp_add]
  congr 1
  change -(Q:ℂ)*upperVerticalPotential C eps w+2*(Q:ℂ)*(G-ell/2) =
    (Q:ℂ)*(G-localG u h R lam eps w (rootSheet a u w (-T)))
  linear_combination (Q:ℂ)*hsumG

/-- A full period of ℓ does not alter the gauge coefficient. Applied
with n=-1 this changes the upper +λπi branch to the manuscript's -λπi. -/
theorem upperVertical_gauge_integer_period {Q lam : ℝ} {p n : ℤ}
    (hp : Q*lam=(p:ℝ)) (G ell : ℂ) :
    Complex.exp (2*(Q:ℂ)*(G-(ell+(n:ℂ)*(2*(Real.pi:ℂ)*I)*(lam:ℂ))/2)) =
      Complex.exp (2*(Q:ℂ)*(G-ell/2)) := by
  have hpC : (Q:ℂ)*(lam:ℂ)=(p:ℂ) := by exact_mod_cast hp
  have H :
      2*(Q:ℂ)*(G-(ell+(n:ℂ)*(2*(Real.pi:ℂ)*I)*(lam:ℂ))/2) =
      2*(Q:ℂ)*(G-ell/2)+((-(p*n):ℤ):ℂ)*(2*(Real.pi:ℂ)*I) := by
    push_cast
    linear_combination (-(n:ℂ)*(2*(Real.pi:ℂ)*I))*hpC
  rw [H,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.upperVertical_actual_root_radii
#print axioms Nuttall.DeficitI.upperVertical_actual_gauge_phase
#print axioms Nuttall.DeficitI.upperVertical_gauge_integer_period
