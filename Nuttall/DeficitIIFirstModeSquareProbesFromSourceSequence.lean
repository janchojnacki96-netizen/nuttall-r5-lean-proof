import Nuttall.DeficitIIFirstModeNativeTrimAEFromSupport
import Nuttall.DeficitIIFirstModeAugmentedPhysicalProbes
import Nuttall.DeficitID10NativeBoundaryActualSignedTrimProbeFields

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology Interval
noncomputable section
set_option autoImplicit false

/-- Fill the local native probe input of the square band theorem directly
from one global sequence on the same native sources. Unlike the Part I
boundary record this does not need its logarithmic radius or D9 constants. -/
theorem firstMode_square_local_native_probes_of_source_sequence
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (κ : ℕ → ℝ) (H : ℂ → D8Row)
    (Hp Hm : D8StoppedArcIndex G.E G.N G.R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex G.E G.N G.R → ℝ → D8JumpMatrix)
    {n : ℕ} {Y : Fin (n+2) → ℝ} {T : ℝ} {Γ : Set ℂ}
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T Γ)
    (lb ub : ∀ i : Fin (n+1), Fin (P.m i) → ℝ)
    (inv : ∀ i : Fin (n+1), Fin (P.m i) → ℝ → ℝ) :
    let A := d10StoppedSource G.E G.N G.R
    let lo := fun i : Fin (n+1) => Y i.castSucc
    let hi := fun i : Fin (n+1) => Y i.succ
    let α := fun (δ : ℝ) (i : Fin (n+1)) => lo i+δ
    let β := fun (δ : ℝ) (i : Fin (n+1)) => hi i-δ
    (∀ i e j, P.label i e = Sum.inl j →
      (StrictMonoOn (fun s => ((A j).point s).im) (Icc (lb i e) (ub i e)) ∨
        StrictAntiOn (fun s => ((A j).point s).im) (Icc (lb i e) (ub i e))) ∧
      ∀ t ∈ Ioo (lo i) (hi i),
        inv i e t ∈ Ioo (lb i e) (ub i e) ∧ ((A j).point (inv i e t)).im = t ∧
        (A j).point (inv i e t) = cartPoint (P.X i e.castSucc.succ t) t ∧
        inv i e t ∈ (A j).support) →
    (∀ j, ∀ᵐ s ∂(volume : Measure ℝ).restrict (A j).support,
      Hp j s = d8RowMul (Hm j s) (1+Δ j s) ∧
      Tendsto (fun n => H (d10StoppedProbe circle kind 1 (κ n) j s)) atTop (𝓝 (Hp j s)) ∧
      Tendsto (fun n => H (d10StoppedProbe circle kind (-1) (κ n) j s)) atTop (𝓝 (Hm j s))) →
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i, lo i < α δ i ∧ α δ i ≤ β δ i ∧ β δ i < hi i) →
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i e j, P.label i e = Sum.inl j →
      let o := d8StoppedContourOrientation circle kind j.1
      let S := uIoc (min (inv i e (α δ i)) (inv i e (β δ i)))
        (max (inv i e (α δ i)) (inv i e (β δ i)))
      o ≠ 0 ∧
      (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → Hp j s = d8RowMul (Hm j s) (1+Δ j s)) ∧
      (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → ∀ k : Fin 2,
        Tendsto (fun n => (H (openedLipPhysicalNormal ((A j).point s)
          ((A j).tangent s) o (κ n))).ofLp k) atTop (𝓝 ((Hp j s).ofLp k)) ∧
        Tendsto (fun n => (H (openedLipPhysicalNormal ((A j).point s)
          ((A j).tangent s) (-o) (κ n))).ofLp k) atTop (𝓝 ((Hm j s).ofLp k))) := by
  intro A lo hi α β hFrag hBanks hSmall
  filter_upwards [hSmall] with δ hδ
  intro i e j hj o S
  obtain ⟨hα,hαβ,hβ⟩ := hδ i
  obtain ⟨hMono,hInv⟩ := hFrag i e j hj
  have ho : o ≠ 0 := by
    rcases d8StoppedContourOrientation_sign circle kind hCircle j.1 with h|h
    · rw [show o=1 from h]; norm_num
    · rw [show o= -1 from h]; norm_num
  have ha := native_trim_ae_of_supported_inverse ((A j).point)
    (P.X i e.castSucc.succ) (inv i e) (A j).support (A j).support_measurable _
    hα hαβ hβ rfl rfl hMono hInv (hBanks j)
  refine ⟨ho,ha.mono (fun _ hs ht => (hs ht).1),?_⟩
  filter_upwards [ha] with s hS hs k
  have hc : Continuous (fun w : D8Row => w.ofLp k) :=
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℂ))
  obtain ⟨_,hp,hm⟩ := hS hs
  constructor
  · have hh := hc.continuousAt.tendsto.comp hp
    simpa only [Function.comp_def,d10StoppedProbe,openedLipPhysicalNormal,o,A,mul_one] using hh
  · have hh := hc.continuousAt.tendsto.comp hm
    simpa only [Function.comp_def,d10StoppedProbe,openedLipPhysicalNormal,o,A,mul_neg,neg_mul,mul_one] using hh

end
end Nuttall.DeficitII
