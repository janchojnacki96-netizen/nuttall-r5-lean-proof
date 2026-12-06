import Nuttall.LaplaceDensityMomentLimit
import Nuttall.UpperToeplitzConvolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Cast

namespace Nuttall

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable def normalizedDerivZero (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n g 0/(n.factorial:ℝ)

theorem normalizedDerivZero_product (f g : ℝ → ℝ) (n : ℕ)
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) :
    normalizedDerivZero (f*g) n =
      upperToeplitzConvolution (normalizedDerivZero f) (normalizedDerivZero g) n := by
  rw [normalizedDerivZero, iteratedDeriv_mul hf hg, Finset.sum_div, upperToeplitzConvolution]
  apply Finset.sum_congr rfl
  intro i hi
  have H := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hc : (n.choose i:ℝ) = (n.factorial:ℝ)/((i.factorial:ℝ)*((n-i).factorial:ℝ)) :=
    Nat.cast_choose ℝ H
  rw [hc,normalizedDerivZero,normalizedDerivZero]
  have hfn : (n.factorial:ℝ) ≠ 0 := by positivity
  have hfi : (i.factorial:ℝ) ≠ 0 := by positivity
  have hfj : ((n-i).factorial:ℝ) ≠ 0 := by positivity
  field_simp [hfn,hfi,hfj] <;> ring

/-- Identify the analytic extension's coefficients with the density's
actual factorial-normalized moments. No undamped moment is assumed. -/
theorem normalizedDerivZero_eq_signed_densityMoment {f g : ℝ → ℝ}
    (hf : Measurable f) (hnn : ∀ t, 0≤f t)
    (hi : IntegrableOn f (Ioi (0:ℝ)) volume)
    {ε : ℝ} (hε : 0<ε)
    (he : ∀ s ∈ Ioo (0:ℝ) ε, weightedLaplaceDensity f 0 s=g s)
    (n : ℕ) (hg : ContinuousAt (iteratedDeriv n g) 0) :
    IntegrableOn (fun t => t^n*f t) (Ioi (0:ℝ)) volume ∧
      normalizedDerivZero g n =
        (-1:ℝ)^n * ((∫ t in Ioi (0:ℝ),t^n*f t)/(n.factorial:ℝ)) := by
  have he' : iteratedDeriv n (weightedLaplaceDensity f 0) =ᶠ[𝓝[Set.Ioi 0] 0]
      iteratedDeriv n g := by
    have H₀ : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, s < ε :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hε)
    filter_upwards [H₀,self_mem_nhdsWithin] with s h₁ h₀
    have hN : Ioo (0:ℝ) ε ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨h₀,h₁⟩
    have hfg : weightedLaplaceDensity f 0 =ᶠ[𝓝 s] g := Filter.Eventually.mono hN he
    exact hfg.iteratedDeriv_eq n
  have hL : Tendsto (fun s => (-1:ℝ)^n*iteratedDeriv n (weightedLaplaceDensity f 0) s)
      (𝓝[Set.Ioi 0] 0) (𝓝 ((-1:ℝ)^n*iteratedDeriv n g 0)) := by
    refine ((hg.tendsto.mono_left nhdsWithin_le_nhds).const_mul ((-1:ℝ)^n)).congr' ?_
    exact he'.symm.mono fun s h => congrArg (fun y : ℝ => (-1:ℝ)^n*y) h
  obtain ⟨hI,hE⟩ := densityMoment_eq_of_laplace_deriv_limit hf hnn hi n hL
  refine ⟨hI,?_⟩
  have h : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  rw [normalizedDerivZero,hE,mul_div_assoc,← mul_assoc,h,one_mul]

/-- A local reciprocal identity becomes the exact signed convolution by
differentiating and dividing by factorials. -/
theorem normalizedDerivZero_reciprocal {F G : ℝ → ℝ}
    (n : ℕ) (hF : ContDiffAt ℝ n F 0) (hG : ContDiffAt ℝ n G 0)
    (hrec : F*G =ᶠ[𝓝 (0:ℝ)] (fun _ => 1)) :
    upperToeplitzConvolution (normalizedDerivZero F) (normalizedDerivZero G) n =
      if n=0 then 1 else 0 := by
  rw [← normalizedDerivZero_product F G n hF hG,normalizedDerivZero,hrec.iteratedDeriv_eq n]
  cases n with
  | zero => simp
  | succ n => simp [iteratedDeriv_const]

#print axioms normalizedDerivZero_product
#print axioms normalizedDerivZero_eq_signed_densityMoment
#print axioms normalizedDerivZero_reciprocal

end Nuttall
