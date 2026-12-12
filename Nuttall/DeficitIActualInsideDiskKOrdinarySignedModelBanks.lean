import Nuttall.DeficitIActualInsideDiskCutNegativeAxisNoReentry
import Nuttall.DeficitIActualCutDirectOrdinaryModelBankSign

namespace Nuttall.DeficitI.LensCommonCollar
open Complex Metric Set Filter TruncatedDeformation CurvedRoot LensHorizontalOverlap
open scoped Topology

/-- For every regular physical K point in either literal open Airy
disk, its actual chart angle meets the negative axis and both
signed ordinary imaginary bank limits lie on the correct open
side. This uses actual cut no-reentry, not a fixed t₀,t₁ window. -/
theorem actual_inside_disk_K_ordinary_signed_model_banks
    {Q : Scales} {a b ρ y : ℝ} {F FPrime FSecond Z ZPrime : ℂ→ℂ} {χ : ℝ→ℝ}
    (tip : Bool)
    (D : Chart Q (cartPoint a (if tip then b else -b)) F FPrime FSecond Z ZPrime
      (if tip then 1 else -1))
    (hρ : 0<ρ) (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hb : 0<b) (hends : χ (-b)=a ∧ χ b=a)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hCut : ∀ s∈Icc 0 Q.S, Z (-(s:ℂ))∈curvedCut b χ)
    (hy : y∈Ioo (-b) b) :
    let A := cartPoint a (if tip then b else -b)
    let σ : ℝ := if tip then 1 else -1
    let k := cartPoint (χ y) y
    ‖k-A‖<ρ →
    (∃ v : ℂ, curvedCut b χ ∩ {z : ℂ | ‖z-A‖=ρ}={v}) →
    (F k).re<0 ∧ (F k).im=0 ∧
    (∀ᶠ w in 𝓝 k,
      (w.re<χ w.im → (-σ)*(F w).im<0) ∧
      (χ w.im<w.re → 0<(-σ)*(F w).im)) := by
  intro A σ k hNear hSingle
  let γ := fun s : ℝ => graphPoint χ s
  have hCartesian (s : ℝ) : γ s=cartPoint (χ s) s := by
    change (χ s:ℂ)+(s:ℂ)*I=(χ s:ℂ)+I*(s:ℂ)
    rw [mul_comm I (s:ℂ)]
  have hk0 : γ y=k := hCartesian y
  have hΓK (s : ℝ) (hs : s∈Ioo (-b) b) : γ s∈curvedCut b χ := by
    rw [hCartesian]
    change (cartPoint (χ s) s).im∈Icc (-b) b ∧
      (cartPoint (χ s) s).re=χ (cartPoint (χ s) s).im
    simp only [cartPoint_im,cartPoint_re]
    exact ⟨Ioo_subset_Icc_self hs,True.intro⟩
  have hΓA (s : ℝ) (hs : s∈Ioo (-b) b) : γ s≠A := by
    intro he
    have h := congrArg Complex.im he
    rw [hCartesian,cartPoint_im] at h
    cases tip
    · change s=(cartPoint a (-b)).im at h
      rw [cartPoint_im] at h
      exact hs.1.ne h.symm
    · change s=(cartPoint a b).im at h
      rw [cartPoint_im] at h
      exact hs.2.ne h
  have hkK : k∈curvedCut b χ := hk0 ▸ hΓK y hy
  have hkA : k≠A := hk0 ▸ hΓA y hy
  obtain ⟨t,ht,hZ,hFk⟩ := actual_inside_disk_cut_negative_axis_of_single_contact tip D
    hρ hR hS hb hends hχ hCut hkK hNear hkA hSingle
  have hyC : ContinuousAt χ y :=
    ((hχ.mono Ioo_subset_Icc_self) y hy).continuousAt (isOpen_Ioo.mem_nhds hy)
  have hγC : ContinuousAt γ y := by
    have h1 : ContinuousAt (fun s : ℝ => (χ s:ℂ)) y :=
      Complex.continuous_ofReal.continuousAt.comp hyC
    have h2 : ContinuousAt (fun s : ℝ => (s:ℂ)) y := Complex.continuous_ofReal.continuousAt
    exact h1.add (h2.mul continuousAt_const)
  have hMem : γ y∈ball A ρ := by simpa only [hk0,mem_ball,dist_eq_norm] using hNear
  have hNear' : ∀ᶠ s in 𝓝 y, γ s∈ball A ρ := hγC (isOpen_ball.mem_nhds hMem)
  have hAxis : ∀ᶠ s in 𝓝 y, (F (γ s)).im=0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hy,hNear'] with s hs hsD
    have hsNear : ‖γ s-A‖<ρ := by simpa only [mem_ball,dist_eq_norm] using hsD
    obtain ⟨r,hr,_,hf⟩ := actual_inside_disk_cut_negative_axis_of_single_contact tip D
      hρ hR hS hb hends hχ hCut (hΓK s hs) hsNear (hΓA s hs) hSingle
    simp only [hf,Complex.neg_im,Complex.ofReal_im,neg_zero]
  have hkR : k∈ball A Q.R := by
    rw [mem_ball,dist_eq_norm]
    exact hNear.trans_le (by linarith only [hR,hρ])
  have hkIm : k.im=y := cartPoint_im _ _
  have hkRe : k.re=χ k.im := by rw [hkIm]; exact cartPoint_re _ _
  have hh : ∀ᶠ s in 𝓝 k.im, (F (graphPoint χ s)).im=0 := by simpa only [hkIm] using hAxis
  have hSgn := D.ordinary_model_sign_near_actual_cut_no_radial_margin hkR hkRe
    (by simpa only [hkIm] using hyC) ht.1 ht.2 hZ.symm hh
  exact ⟨by simpa only [hFk,Complex.neg_re,Complex.ofReal_re] using neg_lt_zero.mpr ht.1,
    by simp only [hFk,Complex.neg_im,Complex.ofReal_im,neg_zero], hSgn⟩

end Nuttall.DeficitI.LensCommonCollar

#print axioms Nuttall.DeficitI.LensCommonCollar.actual_inside_disk_K_ordinary_signed_model_banks
