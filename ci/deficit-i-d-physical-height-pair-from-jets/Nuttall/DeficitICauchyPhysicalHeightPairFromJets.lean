import Nuttall.DeficitICauchySignedHeightArclength
import Nuttall.DeficitICauchyHeightCompactTaylor

/-! A compact true graph block in each row order. Clamping is only
an extension device for representatives; every physical source and
target stays in the declared height interval. -/

noncomputable section

open Complex MeasureTheory Set Filter
open scoped ENNReal

namespace Nuttall.DeficitI

def cauchyPhysicalHeightUnitKernel (g k : ℝ → ℝ) (σ : ℂ) (s t : ℝ) : ℂ :=
  cauchyArcCauchyScale σ *
    (cauchyCurveUnitTangent (cauchyHeightGraphVelocity (deriv g t)) /
      (((g t : ℂ)+(t : ℂ)*Complex.I)-((k s : ℂ)+(s : ℂ)*Complex.I)))

/-- Exact arclength-declared L² operator for the two actual graphs.
The sign ε specifies the target side, while σ is solely the
orientation coefficient of the physical source. -/
theorem cauchyPhysicalHeightPair_of_jets
    {a b ρ c C B K ε : ℝ} {g k : ℝ → ℝ}
    (hab : a ≤ b) (hρ : 0 < ρ) (hc : 0 < c) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hε : ε = 1 ∨ ε = -1) (σ : ℂ)
    (hG : ∀ t ∈ Icc a b, HasDerivAt g (deriv g t) t)
    (hG₂ : ∀ t ∈ Icc a b, HasDerivAt (deriv g) (deriv (deriv g) t) t)
    (hK₁ : ∀ t ∈ Icc a b, HasDerivAt k (deriv k t) t)
    (hSlope : ∀ t ∈ Icc a b, |deriv g t| ≤ B ∧ |deriv k t| ≤ B)
    (hSecond : ∀ t ∈ Icc a b, |deriv (deriv g) t| ≤ K)
    (hGap : ∀ t ∈ Icc a b, c*ρ ≤ ε*(k t-g t) ∧ ε*(k t-g t) ≤ C*ρ) :
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν := cauchyHeightGraphArclengthMeasure μ (fun t => deriv g (d8HeightClamp a b t))
    let μt := cauchyHeightGraphArclengthMeasure μ (fun t => deriv k (d8HeightClamp a b t))
    let c₀ := c/(1+B^2)
    let A := C*(2+(2*(B*C)^2+1)/(c₀^2))
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μt,
      ‖T‖ ≤ Real.sqrt (B+1) *
        (A*‖σ‖+‖cauchyArcCauchyScale σ‖*(K+(B+1)*K/2)*(b-a)) ∧
      ∀ f : Lp ℂ 2 ν, (T f : ℝ → ℂ) =ᵐ[μt]
        fun s => ∫ t, cauchyPhysicalHeightUnitKernel g k σ s t*f t ∂ν := by
  intro μ ν μt c₀ A
  let S := Icc a b
  let gc (y : ℝ) := g (d8HeightClamp a b y)
  let kc (y : ℝ) := k (d8HeightClamp a b y)
  let m (y : ℝ) := deriv g (d8HeightClamp a b y)
  let n (y : ℝ) := deriv k (d8HeightClamp a b y)
  let d (y : ℝ) := ε*(kc y-gc y)
  let V := B+1
  have hgc : Continuous gc := d8HeightClamp_comp_continuous hab
    (fun y hy => (hG y hy).continuousAt.continuousWithinAt)
  have hkc : Continuous kc := d8HeightClamp_comp_continuous hab
    (fun y hy => (hK₁ y hy).continuousAt.continuousWithinAt)
  have hm : Continuous m := d8HeightClamp_comp_continuous hab
    (fun y hy => (hG₂ y hy).continuousAt.continuousWithinAt)
  have hd : Continuous d := continuous_const.mul (hkc.sub hgc)
  have hVS : 0 ≤ V := by dsimp only [V]; positivity
  have hVel (t : ℝ) (ht : t ∈ S) :
      ‖cauchyHeightGraphVelocity (m t)‖ ≤ V ∧ ‖cauchyHeightGraphVelocity (n t)‖ ≤ V := by
    have H := hSlope t ht
    have h₁ : ‖cauchyHeightGraphVelocity (m t)‖ ≤ |deriv g t|+1 := by
      simpa only [m,d8HeightClamp_eq ht,cauchyHeightGraphVelocity,
        Complex.norm_real,Real.norm_eq_abs,Complex.norm_I] using norm_add_le ((deriv g t : ℝ) : ℂ) Complex.I
    have h₂ : ‖cauchyHeightGraphVelocity (n t)‖ ≤ |deriv k t|+1 := by
      simpa only [n,d8HeightClamp_eq ht,cauchyHeightGraphVelocity,
        Complex.norm_real,Real.norm_eq_abs,Complex.norm_I] using norm_add_le ((deriv k t : ℝ) : ℂ) Complex.I
    have h₁' : |deriv g t|+1 ≤ V := by
      dsimp only [V]
      linarith only [H.1]
    have h₂' : |deriv k t|+1 ≤ V := by
      dsimp only [V]
      linarith only [H.2]
    exact ⟨h₁.trans h₁',h₂.trans h₂'⟩
  have hDepth (t : ℝ) (ht : t ∈ S) : c*ρ ≤ d t ∧ d t ≤ C*ρ := by
    simpa only [d,gc,kc,d8HeightClamp_eq ht] using hGap t ht
  have hTaylor (s : ℝ) (hs : s ∈ S) (t : ℝ) (ht : t ∈ S) :
      |m t-m s| ≤ K*|t-s| ∧ |gc t-gc s-(t-s)*m s| ≤ K*(t-s)^2/2 := by
    simpa only [m,gc,d8HeightClamp_eq hs,d8HeightClamp_eq ht] using
      d8HeightGraph_realTaylor hG hG₂ hSecond hs ht
  obtain ⟨H,hH,hHRow⟩ := cauchyHeightPair_operator (ε := ε)
    hab hρ hc hC hB hK hVS hgc.measurable hm.measurable hd.measurable hε σ
    (fun s hs => by simpa only [m,d8HeightClamp_eq hs] using (hSlope s hs).1)
    (fun s hs => (hDepth s hs).1) (fun s hs => (hDepth s hs).2)
    (fun s hs => (hVel s hs).1)
    (fun s hs t ht => (hTaylor s hs t ht).1) (fun s hs t ht => (hTaylor s hs t ht).2)
  have hHM : 0 ≤ A*‖σ‖+‖cauchyArcCauchyScale σ‖*(K+V*K/2)*(b-a) :=
    (norm_nonneg H).trans hH
  have hMem : ∀ᵐ s ∂μ, s ∈ S := ae_restrict_mem measurableSet_Icc
  obtain ⟨T,hT,hTR⟩ := cauchyHeightPair_arclength_of_height hm.measurable hVS hHM
    (hMem.mono fun s hs => (hVel s hs).2) H hH hHRow
  refine ⟨T,hT,?_⟩
  intro f
  have hMS : ∀ᵐ s ∂μt, s ∈ S := hMem.filter_mono
    (withDensity_absolutelyContinuous μ (fun t =>
      ENNReal.ofReal ‖cauchyHeightGraphVelocity (n t)‖)).ae_le
  have hMT : ∀ᵐ t ∂ν, t ∈ S := hMem.filter_mono
    (withDensity_absolutelyContinuous μ (fun t =>
      ENNReal.ofReal ‖cauchyHeightGraphVelocity (m t)‖)).ae_le
  filter_upwards [hTR f,hMS] with s hsRow hs
  rw [hsRow]
  apply integral_congr_ae
  filter_upwards [hMT] with t ht
  have hD : gc t-gc s-ε*d s = g t-k s := by
    dsimp only [d,gc,kc]
    rw [d8HeightClamp_eq hs,d8HeightClamp_eq ht]
    rcases hε with he | he <;> rw [he] <;> ring
  have hDen :
      (((gc t-gc s-ε*d s : ℝ) : ℂ)+((t-s : ℝ) : ℂ)*Complex.I) =
      ((g t : ℂ)+(t : ℂ)*Complex.I)-((k s : ℂ)+(s : ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [hD,Complex.mul_im,Complex.mul_re]
  rw [cauchyHeightPairUnitKernel,cauchyPhysicalHeightUnitKernel,hDen,
    show m t = deriv g t by simp only [m,d8HeightClamp_eq ht]]

end Nuttall.DeficitI
