import Nuttall.DeficitICurvedRoot
import Nuttall.DeficitILensActualDiskExitWedge

namespace Nuttall.DeficitI
open Complex Set Filter Metric CurvedRoot CurvedQuarterRoot TruncatedDeformation LensCommonCollar
open scoped Topology
noncomputable section

set_option maxHeartbeats 1100000 in
/-- At a regular upper K point the literal outgoing wedge is absent
on both whole ordinary filters, although the two principal angles
approach +π and −π. The reference point is not independently rotated:
strict radial monotonicity enforces the same physical vertical ray. -/
theorem actual_upper_K_wedge_inactive_ordinary_banks
    {Q : Scales} {F F₁ F₂ L : ℂ→ℂ} {a b ρ dlo dhi y : ℝ} {χ : ℝ→ℝ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) F F₁ F₂ D.Z D.Z₁ 1)
    (hρ : 0<ρ) (hdhi : 0<dhi) (hρR : 2*ρ ≤ Q.R) (hρS : Q.U*(2*ρ) ≤ Q.S)
    (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8)
    (hAxis : ∀ t∈Icc 0 Q.S, D.Z (-(t:ℂ))∈curvedCut b χ) :
    let k := cartPoint (χ y) y
    let A := cartPoint a b
    let ℓW := 𝓝[betweenCuts a b χ] k
    let ℓE := 𝓝[rightPatch a b χ] k
    0 < ‖k-A‖ → ‖k-A‖ ≤ ρ →
    Tendsto (fun z => (F z).arg) ℓW (𝓝 Real.pi) →
    Tendsto (fun z => (F z).arg) ℓE (𝓝 (-Real.pi)) →
    (∀ᶠ z in ℓW, ¬ physicalSameRadiusExitWedge F A I 1 (2*ρ) z) ∧
    (∀ᶠ z in ℓE, ¬ physicalSameRadiusExitWedge F A I 1 (2*ρ) z) := by
  intro k A ℓW ℓE hr₀ hrρ hW hE
  let r := ‖k-A‖
  have hr : 0 < r := hr₀
  have hr₂ : 2*r ≤ 2*ρ := mul_le_mul_of_nonneg_left hrρ (by norm_num)
  have hrR := hr₂.trans hρR
  have hrS := (mul_le_mul_of_nonneg_left hr₂ Q.U_pos.le).trans hρS
  have hA : A∈closedBall A Q.R := mem_closedBall_self
    ((mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hρ.le).trans hρR)
  have hK : 0 ≤ Q.K := (norm_nonneg _).trans (C.forward A hA).2.2.2
  have hrK := (mul_le_mul_of_nonneg_left hr₂ hK).trans hSmall
  obtain ⟨T,hTC,hT⟩ := actual_circle_continuous_same_radius_anchor D C hdhi hr hrR hrS hrK
    Complex.norm_I (show ‖k-A‖=r from rfl)
  have hTk := Filter.Eventually.self_of_nhds hT
  let X : ℝ→ℂ := fun t => A+t•I
  have hX : Continuous X := continuous_const.add (continuous_id.smul continuous_const)
  have hDist : ‖X (T k)-A‖=T k := by
    simp only [X,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hTk.1.1.le,Complex.norm_I,mul_one]
  have hRefR : X (T k)∈closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm,hDist]
    exact hTk.1.2.le.trans hrR
  have hRefS : F (X (T k))∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact (C.forward_norm_le_dist_tip hRefR).trans (by
      rw [hDist]
      exact (mul_le_mul_of_nonneg_left hTk.1.2.le Q.U_pos.le).trans hrS)
  have hRefIm : (X (T k)).im=b+T k := by
    simp only [X,A,Complex.add_im,cartPoint_im,Complex.real_smul,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero]
  have hRefOff : X (T k)∉curvedCut b χ := by
    intro h
    have H := h.1.2
    rw [hRefIm] at H
    linarith only [H,hTk.1.1]
  have hRefSlit : F (X (T k))∈slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! H
    let t := -(F (X (T k))).re
    have ht₀ : 0 ≤ t := neg_nonneg.mpr H.1
    have htEq : F (X (T k))= -(t:ℂ) := by
      apply Complex.ext
      · simp [t,Complex.neg_re]
      · simp [H.2]
    have ht : t∈Icc 0 Q.S := by
      refine ⟨ht₀,?_⟩
      rwa [mem_closedBall,dist_zero_right,htEq,norm_neg,Complex.norm_of_nonneg ht₀] at hRefS
    have hRight := C.left _ hRefR hRefS
    rw [htEq] at hRight
    exact hRefOff (hRight ▸ hAxis t ht)
  let g : ℂ→ℝ := fun z => (F (X (T z))).arg
  have hXT : ContinuousAt (fun z => X (T z)) k :=
    (hX.continuousAt : ContinuousAt X (T k)).comp hTC
  have hFC : ContinuousAt F (X (T k)) := (C.forward _ hRefR).1.continuousAt
  have hXTT : Tendsto (fun z => X (T z)) (𝓝 k) (𝓝 (X (T k))) := hXT
  have hFX : Tendsto (fun z => F (X (T z))) (𝓝 k) (𝓝 (F (X (T k)))) :=
    hFC.tendsto.comp hXTT
  have hArg : Tendsto Complex.arg (𝓝 (F (X (T k)))) (𝓝 (F (X (T k))).arg) :=
    Complex.continuousAt_arg hRefSlit
  have hg : ContinuousAt g k := hArg.comp hFX
  have hMono := actual_forward_ray_radius_strictMono D C hdhi Complex.norm_I
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hρ.le) hρR hSmall
  constructor
  · filter_upwards [hW.eventually (Ioi_mem_nhds Real.pi_pos)] with z hz
    rintro ⟨t,ht,hEq,hlt,hneg⟩
    exact lt_asymm hz (by simpa only [one_mul] using hneg)
  · have hgE : Tendsto g ℓE (𝓝 (g k)) := hg.tendsto.mono_left nhdsWithin_le_nhds
    have hDiff : Tendsto (fun z => g z-(F z).arg) ℓE (𝓝 (g k-(-Real.pi))) := hgE.sub hE
    have hPos : 0 < g k-(-Real.pi) := sub_pos.mpr (Complex.neg_pi_lt_arg _)
    filter_upwards [hT.filter_mono (show ℓE ≤ 𝓝 k from nhdsWithin_le_nhds),
      hDiff.eventually (Ioi_mem_nhds hPos)] with z hzT hzGap
    rintro ⟨t,ht,hEq,hlt,hneg⟩
    have hTρ : T z∈Ioo 0 (2*ρ) := ⟨hzT.1.1,hzT.1.2.trans_le hr₂⟩
    have heq : t=T z := hMono.injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hTρ)
      (hEq.trans hzT.2.symm)
    subst t
    have hlt' : g z < (F z).arg := by simpa only [one_mul,g,X] using hlt
    exact lt_asymm hlt' (sub_pos.mp hzGap)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_upper_K_wedge_inactive_ordinary_banks
