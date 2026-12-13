import Nuttall.DeficitIActualInsideDiskKOrdinarySignedModelBanks
import Nuttall.DeficitIActualUpperKNegativeAxisAngleBanks
import Nuttall.DeficitILensActualCircleLocalClassifier

namespace Nuttall.DeficitII

open Complex Set Filter Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensPhysicalOrientation

open scoped Topology

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1500000 in
/-- Literal ordinary lens labels on regular K
    inside either physical Airy disk.
    Independent of the weight and stopped row. -/
theorem firstMode_inside_K_circle_labels
    {Q : Scales} {a b ρ y : ℝ}
    {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    {χ : ℝ → ℝ}
    (tip : Bool)
    (C : Chart Q
      (cartPoint a (if tip then b else -b))
      F F₁ F₂ Z Z₁
      (if tip then 1 else -1))
    (hρ : 0 < ρ)
    (hR : 2*ρ ≤ Q.R)
    (hS : Q.U*(2*ρ) ≤ Q.S)
    (hb : 0 < b)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hAxis : ∀ s ∈ Icc 0 Q.S,
      Z (-(s:ℂ)) ∈ curvedCut b χ)
    (hy : y ∈ Ioo (-b) b)
    (hNear :
      ‖cartPoint (χ y) y -
        cartPoint a (if tip then b else -b)‖ < ρ)
    (hSingle : ∃ v : ℂ,
      curvedCut b χ ∩
        {z : ℂ |
          ‖z-cartPoint a
            (if tip then b else -b)‖=ρ}={v}) :

    let k := cartPoint (χ y) y
    let west := 𝓝[betweenCuts a b χ] k
    let east := 𝓝[rightPatch a b χ] k

    (∀ᶠ z in west,
      endpointCircleLensRegion tip (F z)=some true) ∧

    (∀ᶠ z in east,
      endpointCircleLensRegion tip (F z)=some false) := by

  intro k west east

  obtain ⟨hRe,hIm,hSigns⟩ :=
    actual_inside_disk_K_ordinary_signed_model_banks
      tip C hρ hR hS hb hEnds hχ hAxis
      hy hNear hSingle

  have hkR :
      k ∈ closedBall
        (cartPoint a (if tip then b else -b))
        Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hNear.le.trans
      (by linarith only [hR,hρ])

  have hFc : ContinuousAt F k :=
    (C.forward _ hkR).1.continuousAt

  have hW : ∀ᶠ z in west,
      (-(if tip then (1:ℝ) else -1))*(F z).im<0 := by

    filter_upwards [
      hSigns.filter_mono
        (show west ≤ 𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in west, z ∈ betweenCuts a b χ)]
      with z hz hs

    exact hz.1 hs.2.2

  have hE : ∀ᶠ z in east,
      0<(-(if tip then (1:ℝ) else -1))*(F z).im := by

    filter_upwards [
      hSigns.filter_mono
        (show east ≤ 𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in east, z ∈ rightPatch a b χ)]
      with z hz hs

    exact hz.2 hs.2.2

  have hPos {l : Filter ℂ}
      (hl : l ≤ 𝓝 k)
      (hi : ∀ᶠ z in l, 0<(F z).im) :
      ∀ᶠ z in l,
        endpointCircleLensRegion tip (F z)=some tip := by

    have hF :
        Tendsto F l
          (𝓝[{v : ℂ | 0≤v.im}] (F k)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hFc.tendsto.mono_left hl,
          hi.mono (fun _ hz => hz.le)⟩

    have hArg :=
      (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        hRe hIm).comp hF

    filter_upwards [
      hArg.eventually
        (Ioi_mem_nhds
          (show 2*Real.pi/3 < Real.pi by
            linarith only [Real.pi_pos]))]
      with z hz

    change 2*Real.pi/3 < (F z).arg at hz

    rw [endpointCircleLensRegion,if_pos hz] <;>
      cases tip <;> rfl

  have hNeg {l : Filter ℂ}
      (hl : l ≤ 𝓝 k)
      (hi : ∀ᶠ z in l, (F z).im<0) :
      ∀ᶠ z in l,
        endpointCircleLensRegion tip (F z)=some (!tip) := by

    have hF :
        Tendsto F l
          (𝓝[{v : ℂ | v.im<0}] (F k)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hFc.tendsto.mono_left hl,hi⟩

    have hArg :=
      (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
        hRe hIm).comp hF

    filter_upwards [
      hArg.eventually
        (Iio_mem_nhds
          (show -Real.pi < -(2*Real.pi/3) by
            linarith only [Real.pi_pos]))]
      with z hz

    change (F z).arg < -(2*Real.pi/3) at hz

    have hn : ¬ 2*Real.pi/3 < (F z).arg := by
      linarith only [hz,Real.pi_pos]

    rw [endpointCircleLensRegion,
      if_neg hn,if_pos hz] <;>
      cases tip <;> rfl

  cases tip

  · exact ⟨
      hNeg (l:=west) nhdsWithin_le_nhds
        (by simpa only [
          Bool.false_eq_true,if_false,
          neg_neg,one_mul] using hW),
      hPos (l:=east) nhdsWithin_le_nhds
        (by simpa only [
          Bool.false_eq_true,if_false,
          neg_neg,one_mul] using hE)⟩

  · exact ⟨
      hPos (l:=west) nhdsWithin_le_nhds
        (by simpa only [
          if_true,neg_one_mul,neg_lt_zero] using hW),
      hNeg (l:=east) nhdsWithin_le_nhds
        (by simpa only [
          if_true,neg_one_mul,neg_pos] using hE)⟩

end
end Nuttall.DeficitII


