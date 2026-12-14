import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation LensHorizontalOverlap
open scoped Topology
noncomputable section

/-- Lift an exact shifted seam identity to a full ordinary neighborhood.
The evaluator and its fixed-label branches are arbitrary. -/
theorem d8ActualStoppedSeam_eventually_fixed_branch
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (ρ : ℝ) (χ : ℝ → ℝ) {α : Type*}
    (H : ℂ → α) (raw : Option Bool → ℂ → α)
    {w : ℂ}
    (hDisk : ∀ tip : Bool, (E tip).ρ < ‖w-(E tip).chart.tip‖) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    ContinuousAt (G false) w.im → ContinuousAt (G true) w.im → ContinuousAt χ w.im →
    w.re≠G false w.im → w.re≠χ w.im → w.re≠G true w.im →
    (∀ᶠ y in 𝓝 w.im, ∃ l r : ℝ, l<0 ∧ 0<r ∧
      G false y=χ y+l ∧ G true y=χ y+r ∧
      ∀ e : ℝ, e≠l → e≠0 → e≠r → let z := shiftedPoint χ y e
        (∀ tip : Bool, (E tip).ρ≤‖z-(E tip).chart.tip‖) →
        H z=raw (openedGraphLipRegion (G false) (G true) χ z) z) →
    ∀ᶠ z in 𝓝 w, H z=raw (openedGraphLipRegion (G false) (G true) χ w) z := by
  intro G hL hR hχ h₀ h₁ h₂ hSeam
  have hRe : ContinuousAt Complex.re w := Complex.continuous_re.continuousAt
  have hIm : ContinuousAt Complex.im w := Complex.continuous_im.continuousAt
  have hL' : ContinuousAt (fun z => G false z.im) w := hL.tendsto.comp hIm.tendsto
  have hR' : ContinuousAt (fun z => G true z.im) w := hR.tendsto.comp hIm.tendsto
  have hC' : ContinuousAt (fun z => χ z.im) w := hχ.tendsto.comp hIm.tendsto
  have cmp {L R : ℂ→ℝ} (hL : ContinuousAt L w) (hR : ContinuousAt R w) (hN : L w≠R w) :
      ∀ᶠ z in 𝓝 w, L z<R z ↔ L w<R w := by
    rcases lt_or_gt_of_ne hN with hh|hh
    · exact ((hL.sub hR).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hh))).mono
        fun z hz => iff_of_true (sub_neg.mp hz) hh
    · exact ((hR.sub hL).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hh))).mono
        fun z hz => iff_of_false (not_lt_of_gt (sub_neg.mp hz)) (not_lt_of_gt hh)
  have hLab : ∀ᶠ z in 𝓝 w,
      openedGraphLipRegion (G false) (G true) χ z=openedGraphLipRegion (G false) (G true) χ w := by
    filter_upwards [cmp hRe hL' h₀,cmp hR' hRe h₂.symm,cmp hRe hC' h₁] with z hA hB hC
    simp only [openedGraphLipRegion,hA,hB,hC]
  have hN₀ : ∀ᶠ z in 𝓝 w, z.re≠G false z.im :=
    (hRe.sub hL').tendsto.eventually ((isOpen_compl_singleton).mem_nhds (sub_ne_zero.mpr h₀))
      |>.mono (fun _ hz => sub_ne_zero.mp hz)
  have hN₁ : ∀ᶠ z in 𝓝 w, z.re≠χ z.im :=
    (hRe.sub hC').tendsto.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr h₁))
      |>.mono (fun _ hz => sub_ne_zero.mp hz)
  have hN₂ : ∀ᶠ z in 𝓝 w, z.re≠G true z.im :=
    (hRe.sub hR').tendsto.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr h₂))
      |>.mono (fun _ hz => sub_ne_zero.mp hz)
  have hDiskN (t : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (E t).ρ<‖z-(E t).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds (hDisk t))
  filter_upwards [hIm.tendsto.eventually hSeam,hN₀,hN₁,hN₂,hLab,hDiskN false,hDiskN true]
    with z hs hl hC hr hLabz hd₀ hd₁
  obtain ⟨l,r,_,_,hgl,hgr,H'⟩ := hs
  let e := z.re-χ z.im
  have hE₀ : e≠l := by
    intro he
    apply hl
    rw [hgl]
    dsimp only [e] at he
    linarith only [he]
  have hER : e≠r := by
    intro he
    apply hr
    rw [hgr]
    dsimp only [e] at he
    linarith only [he]
  have hEχ : e≠0 := sub_ne_zero.mpr hC
  have hz : shiftedPoint χ z.im e=z := by
    apply Complex.ext
    · simp only [shiftedPoint,graphPoint,e,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
      ring
    · simp only [shiftedPoint,graphPoint,e,Complex.add_im,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,zero_mul,zero_add,add_zero]
  have hd (t : Bool) : (E t).ρ≤‖z-(E t).chart.tip‖ := by
    cases t
    · exact hd₀.le
    · exact hd₁.le
  have huz := H' e hE₀ hEχ hER
  change (∀ tip : Bool, (E tip).ρ≤‖shiftedPoint χ z.im e-(E tip).chart.tip‖) →
    H (shiftedPoint χ z.im e)=raw (openedGraphLipRegion (G false) (G true) χ (shiftedPoint χ z.im e))
      (shiftedPoint χ z.im e) at huz
  rw [hz] at huz
  rw [huz hd,hLabz]


/-- Across a true splice the shifted physical selector determines a single local label away from the three physical abscissae. -/
theorem d8ActualStoppedOuterLensLabel_eventually_fixed_seam
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales) (F : Bool→ℂ→ℂ)
    (ρ : ℝ) (χ : ℝ → ℝ)
    {w : ℂ}
    (hDisk : ∀ tip : Bool, (E tip).ρ<‖w-(E tip).chart.tip‖) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    ContinuousAt (G false) w.im → ContinuousAt (G true) w.im → ContinuousAt χ w.im →
    w.re≠G false w.im → w.re≠χ w.im → w.re≠G true w.im →
    (∀ᶠ y in 𝓝 w.im, ∃ l r : ℝ, l<0 ∧ 0<r ∧
      G false y=χ y+l ∧ G true y=χ y+r ∧
      ∀ e : ℝ, e≠l → e≠0 → e≠r → let z := shiftedPoint χ y e
        (∀ tip : Bool, (E tip).ρ≤‖z-(E tip).chart.tip‖) →
        d8ActualStoppedOuterLensLabel E Q ρ F χ z = openedGraphLipRegion (G false) (G true) χ z) →
    ∀ᶠ z in 𝓝 w, d8ActualStoppedOuterLensLabel E Q ρ F χ z = openedGraphLipRegion (G false) (G true) χ w := by
  intro G hL hR hχ h₀ h₁ h₂ hSeam
  exact d8ActualStoppedSeam_eventually_fixed_branch E Q ρ χ
    (d8ActualStoppedOuterLensLabel E Q ρ F χ) (fun tag _ => tag) hDisk
    hL hR hχ h₀ h₁ h₂ hSeam

/-- Lift the checked actual stopped upper or lower seam identity
from its height/offset presentation to a whole ordinary
neighborhood. Exactly the three physical abscissae (two rails, K)
may need a local excision. No label stability on the raw seam's
arbitrary representative is used at these three contacts. -/
theorem actual_stopped_H_seam_eventually_fixed_raw_bank
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (coef : Fin p→ℂ) (ell : ℂ)
    {w : ℂ}
    (hDisk : ∀ tip : Bool, (E tip).ρ<‖w-(E tip).chart.tip‖) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let raw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ coef ell
    ContinuousAt (G false) w.im → ContinuousAt (G true) w.im → ContinuousAt χ w.im →
    w.re≠G false w.im → w.re≠χ w.im → w.re≠G true w.im →
    (∀ᶠ y in 𝓝 w.im, ∃ l r : ℝ, l<0 ∧ 0<r ∧
      G false y=χ y+l ∧ G true y=χ y+r ∧
      ∀ e : ℝ, e≠l → e≠0 → e≠r → let z := shiftedPoint χ y e
        (∀ tip : Bool, (E tip).ρ≤‖z-(E tip).chart.tip‖) →
        H z=raw (openedGraphLipRegion (G false) (G true) χ z) z) →
    ∀ᶠ z in 𝓝 w, H z=raw (openedGraphLipRegion (G false) (G true) χ w) z := by
  intro G H raw hL hR hχ h₀ h₁ h₂ hSeam
  exact d8ActualStoppedSeam_eventually_fixed_branch E Q ρ χ H raw hDisk
    hL hR hχ h₀ h₁ h₂ hSeam

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_seam_eventually_fixed_raw_bank
