import Nuttall.DeficitICauchyArcGeometry

/-! The exact tangent denominator of a height graph. A signed
horizontal displacement fixes the opposite signed normal side, with
explicit positive depth and a slope cone. -/

noncomputable section

namespace Nuttall.DeficitI

/-- Positive depth and horizontal shift of the actual flat tangent row.
Here d is the positive magnitude of the physical horizontal gap and ε
its sign. The result applies to each of the two row orders. -/
theorem d8HeightGraph_tangentShift
    {ρ c C B m d ε : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hε : ε = 1 ∨ ε = -1) (hSlope : |m| ≤ B)
    (hLower : c*ρ ≤ d) (hUpper : d ≤ C*ρ) :
    let h := d/(1+m^2)
    let x := ε*m*h
    let τ := -ε
    let v : ℂ := (m : ℂ)+Complex.I
    0 < h ∧ (c/(1+B^2))*ρ ≤ h ∧ h ≤ C*ρ ∧ |x| ≤ B*h ∧
      (τ = 1 ∨ τ = -1) ∧
      (∀ u : ℝ, v / (((u*m-ε*d : ℝ) : ℂ)+(u : ℂ)*Complex.I) =
        (((u-x : ℝ) : ℂ)-((τ*h : ℝ) : ℂ)*Complex.I)⁻¹) := by
  intro h x τ v
  have hden : 0 < 1+m^2 := by positivity
  have hdenB : 0 < 1+B^2 := by positivity
  have hd : 0 < d := (mul_pos hc hρ).trans_le hLower
  have hh : 0 < h := div_pos hd hden
  have hδ : h*(1+m^2) = d := div_mul_cancel₀ _ hden.ne'
  have hB : 0 ≤ B := (abs_nonneg m).trans hSlope
  have hm₂ : m^2 ≤ B^2 := by
    have H := (sq_le_sq₀ (abs_nonneg m) hB).2 hSlope
    rwa [sq_abs] at H
  have hmin : (c/(1+B^2))*ρ ≤ h := calc
    _ = (c*ρ)/(1+B^2) := by ring
    _ ≤ _ := (div_le_div_iff₀ hdenB hden).2
      (mul_le_mul hLower (add_le_add le_rfl hm₂) hden.le hd.le)
  have hmax : h ≤ C*ρ := (div_le_iff₀ hden).2 <| hUpper.trans (by
    nlinarith only [mul_nonneg (hd.le.trans hUpper) (sq_nonneg m)])
  have hεabs : |ε| = 1 := by rcases hε with H | H <;> simp [H]
  have hcone : |x| ≤ B*h := by
    dsimp only [x]
    rw [abs_mul,abs_mul,hεabs,one_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_right hSlope hh.le
  have hside : τ = 1 ∨ τ = -1 := by
    rcases hε with H | H
    · exact Or.inr (by simp [τ,H])
    · exact Or.inl (by simp [τ,H])
  refine ⟨hh,hmin,hmax,hcone,hside,?_⟩
  intro u
  let p : ℂ := ((u*m-ε*d : ℝ) : ℂ)+(u : ℂ)*Complex.I
  let k : ℂ := ((u-x : ℝ) : ℂ)-((τ*h : ℝ) : ℂ)*Complex.I
  change v/p = k⁻¹
  have hP : p = v*k := by
    apply Complex.ext
    · simp [p,k,v,x,τ,Complex.mul_re,Complex.mul_im]
      nlinarith only [congrArg (fun z : ℝ => ε*z) hδ]
    · simp [p,k,v,x,τ,Complex.mul_re,Complex.mul_im] <;> ring
  have hv₀ : v ≠ 0 := by
    intro H
    have HH := congrArg Complex.im H
    simp [v] at HH
  have hτ₀ : τ ≠ 0 := by rcases hside with H | H <;> simp [H]
  have hk₀ : k ≠ 0 := by
    have hkIm : k.im = -(τ*h) := by simp [k,Complex.mul_im]
    intro H
    rw [H,Complex.zero_im] at hkIm
    exact (neg_ne_zero.mpr (mul_ne_zero hτ₀ hh.ne')) hkIm.symm
  rw [hP]
  field_simp [hv₀,hk₀] <;> ring

end Nuttall.DeficitI
