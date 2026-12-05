import Nuttall.MomentXiUpperZeros
import Nuttall.MomentSectorZeroPair
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

namespace Nuttall

open Complex
open scoped ComplexConjugate

/-- The reflection across the critical line preserves height. -/
def riemannUpperZeroReflect (s : ℂ) : ℂ := 1-conj s

theorem riemannUpperZeroReflect_re (s : ℂ) : (riemannUpperZeroReflect s).re=1-s.re := by
  simp [riemannUpperZeroReflect]

theorem riemannUpperZeroReflect_im (s : ℂ) : (riemannUpperZeroReflect s).im=s.im := by
  simp [riemannUpperZeroReflect]

theorem riemannUpperZeroReflect_involutive : Function.Involutive riemannUpperZeroReflect := by
  intro s
  simp [riemannUpperZeroReflect]

private theorem riemannXiRegularized_conj_on_strip {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) :
    riemannXiRegularized (conj s) = conj (riemannXiRegularized s) := by
  have hs₀ : s≠0 := by
    intro hs
    simpa [hs] using h₀
  have hs₁ : s≠1 := by
    intro hs
    simpa [hs] using h₁
  have hc₀ : conj s≠0 := by
    intro hc
    exact hs₀ (by simpa using congrArg (conj : ℂ → ℂ) hc)
  have hc₁ : conj s≠1 := by
    intro hc
    exact hs₁ (by simpa using congrArg (conj : ℂ → ℂ) hc)
  rw [riemannXiRegularized_eq_completed _ hc₀ hc₁,
    riemannXiRegularized_eq_completed _ hs₀ hs₁,completedRiemannZeta_conj]
  simp only [map_div₀,map_mul,map_sub,map_one,map_ofNat]

/-- Reflection sends a nontrivial upper zero to another such zero.
This is a pointwise symmetry; multiplicity still has to be transported. -/
theorem riemannUpperZeroReflect_mem {s : ℂ} (hs : s∈riemannUpperStripZeros) :
    riemannUpperZeroReflect s∈riemannUpperStripZeros := by
  obtain ⟨h₀,h₁,hi,hz⟩ := hs
  have hx := (riemannXiRegularized_eq_zero_iff_riemannZeta h₀ h₁).mpr hz
  have hy : riemannXiRegularized (riemannUpperZeroReflect s)=0 := by
    rw [riemannUpperZeroReflect,riemannXiRegularized_one_sub,
      riemannXiRegularized_conj_on_strip h₀ h₁,hx,map_zero]
  have hc₀ : 0<(riemannUpperZeroReflect s).re := by
    rw [riemannUpperZeroReflect_re]
    linarith only [h₁]
  have hc₁ : (riemannUpperZeroReflect s).re<1 := by
    rw [riemannUpperZeroReflect_re]
    linarith only [h₀]
  have hci : 0 < (riemannUpperZeroReflect s).im := by rwa [riemannUpperZeroReflect_im]
  exact ⟨hc₀,hc₁,hci,
    (riemannXiRegularized_eq_zero_iff_riemannZeta hc₀ hc₁).mp hy⟩

/-- The variable for the partner on the same height is the conjugate
variable, including when both variables are positive real. -/
theorem sectorZeroVariable_reflect (δ γ : ℝ) :
    sectorZeroVariable (-δ) γ = conj (sectorZeroVariable δ γ) := by
  have h : (⟨-δ,γ⟩:ℂ) = -conj (⟨δ,γ⟩:ℂ) := by
    apply Complex.ext <;> simp
  unfold sectorZeroVariable
  rw [h,even_two.neg_pow]
  simp only [map_neg,map_inv₀,map_pow]

#print axioms riemannUpperZeroReflect_mem
#print axioms sectorZeroVariable_reflect

end Nuttall
