import Nuttall.DeficitIIFirstModeContinuity
import Nuttall.DeficitIICorrectionContour
import Mathlib.Tactic

/-! A15: uniform physical parameter guards on the five-phase windows.
No determinant or sign hypotheses. Independent of A14's CI. -/
namespace Nuttall.DeficitII

open Filter Set
open Nuttall.DeficitI
open scoped Topology

noncomputable section

/-- Relative epsilon stability directly from A13's Lambert estimate. -/
theorem tempo_physicalEps_ratio_bound
    (q : ℕ) (hq : 0 < q) (t t₀ : ℝ) :
    |tempoPhysicalEps q hq t /
      tempoPhysicalEps q hq t₀ - 1| ≤
      4 * tempoPhysicalEps q hq t * |t-t₀| := by
  let W := tempoPhysicalW q hq t
  let W₀ := tempoPhysicalW q hq t₀
  let e := tempoPhysicalEps q hq t
  let e₀ := tempoPhysicalEps q hq t₀
  have hw : 0 < W := tempo_physicalW_pos q hq t
  have hw₀ : 0 < W₀ := tempo_physicalW_pos q hq t₀
  have he : 0 < e := tempo_physicalEps_pos q hq t

  have heq : e/e₀-1 = e*(W₀-W) := by
    change (1/W)/(1/W₀)-1 = (1/W)*(W₀-W)
    field_simp [hw.ne',hw₀.ne'] <;> ring

  change |e/e₀-1| ≤ 4*e*|t-t₀|
  rw [heq, abs_mul, abs_of_pos he, abs_sub_comm W₀ W]
  calc
    _ ≤ e*(4*|t-t₀|) := mul_le_mul_of_nonneg_left
      (tempo_physicalW_abs_sub_le q hq t t₀) he.le
    _ = _ := by ring

/-- The cubic center error and the mesh give a quadratic relative error. -/
theorem tempo_tuning_eps_relative
    {e₀ ec e r M : ℝ} (he₀ : 0 < e₀)
    (hmesh : r ≤ e₀^3)
    (hcenter : |ec-e₀| ≤ M*e₀^3)
    (hwin : e ∈ Icc (ec-r) (ec+r)) :
    |e/e₀-1| ≤ (M+1)*e₀^2 := by

  have hmove : |e-ec| ≤ r :=
    abs_le.mpr ⟨by linarith only [hwin.1],
      by linarith only [hwin.2]⟩

  have hclose : |e-e₀| ≤ (M+1)*e₀^3 := by
    calc
      _ = |(e-ec)+(ec-e₀)| := by congr 1 <;> ring
      _ ≤ |e-ec|+|ec-e₀| := abs_add_le _ _
      _ ≤ e₀^3+M*e₀^3 :=
        add_le_add (hmove.trans hmesh) hcenter
      _ = _ := by ring

  calc
    _ = |(e-e₀)/e₀| := by rw [sub_div,div_self he₀.ne']
    _ = |e-e₀|/e₀ := by rw [abs_div,abs_of_pos he₀]
    _ ≤ _ := by
      apply (div_le_iff₀ he₀).2
      calc
        _ ≤ (M+1)*e₀^3 := hclose
        _ = _ := by ring

/-- A fixed original Mellin line, below any prescribed positive cubic
height once the quartic buffer is available. -/
theorem tempo_commonLine_cubic_room
    {q : ℕ} (hq : 0 < q) {e c κ : ℝ}
    (he : 0 < e) (hc : 128 ≤ c) (hκ : 0 < κ)
    (hbuf : c/(4*κ) ≤ (q:ℝ)*e^4) :
    let d := 4*(q:ℝ)*e
    let x₀ := c/d
    0 < d ∧ 0 < x₀ ∧ d*x₀ = c ∧
      x₀ ≤ κ*e^3 := by

  intro d x₀
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d :=
    mul_pos (mul_pos (by norm_num) hqR) he
  have hc₀ : 0 < c :=
    (by norm_num : (0:ℝ)<128).trans_le hc
  have hx : 0 < x₀ := div_pos hc₀ hd

  have hline : d*x₀ = c := by
    change d*(c/d) = c
    rw [mul_comm d,div_mul_cancel₀ _ hd.ne']

  refine ⟨hd,hx,hline,?_⟩
  change c/d ≤ κ*e^3
  apply (div_le_iff₀ hd).2
  calc
    c ≤ (q:ℝ)*e^4*(4*κ) :=
      (div_le_iff₀ (mul_pos (by norm_num) hκ)).1 hbuf
    _ = κ*e^3*d := by dsimp only [d]; ring

/-- Uniform in every center and every point of its closed D3 window.
The common line is precisely A14's c/(4*q*e), and its physical
normalization is identified by A7. The accuracy eta and the
cubic-height coefficient κ are arbitrary fixed positive constants. -/
theorem eventually_tempo_tuning_parameter_guards
    (t₀ M c κ η : ℝ) (ht₀ : 0 < t₀) (hM : 0 ≤ M)
    (hc : 128 ≤ c) (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop, ∀ (hq : 0 < q) (ec e : ℝ),
      let e₀ := tempoPhysicalEps q hq t₀
      |ec-e₀| ≤ M*e₀^3 →
      e ∈ Icc (ec-10/(q:ℝ)) (ec+10/(q:ℝ)) →
      let t := tempoPhysicalTime q e
      let d := 4*(q:ℝ)*e
      let x₀ := c/d
      0 < e ∧ 0 < t ∧
      |t-t₀| ≤ (3/2)*(M+1)*e₀ ∧
      |e/e₀-1| ≤ (M+1)*e₀^2 ∧
      |e/e₀-1| ≤ η ∧
      1/2 ≤ e/e₀ ∧ e/e₀ ≤ 3/2 ∧
      tempoCommonEps q hq t = e ∧
      tempoCommonD q hq t = d ∧
      0 < d ∧ 0 < x₀ ∧
      tempoCommonD q hq t*x₀ = c ∧
      128 ≤ tempoCommonD q hq t*x₀ ∧
      x₀ ≤ κ*e^3 := by

  have hM₁ : 0 < M+1 := by linarith only [hM]
  let μ : ℝ := min η (1/2)
  have hμ : 0 < μ := lt_min hη (by norm_num)
  let δ : ℝ := min 1 (μ/(M+1))
  have hδ : 0 < δ :=
    lt_min zero_lt_one (div_pos hμ hM₁)

  have hc₀ : 0 < c :=
    (by norm_num : (0:ℝ)<128).trans_le hc
  have hK : 0 < c/(4*κ) :=
    div_pos hc₀ (mul_pos (by norm_num) hκ)

  filter_upwards [
    eventually_tempo_tuning_window_physical t₀ M ht₀ hM,
    eventually_tempo_mesh_le_cubic t₀,
    eventually_tempo_physicalEps_small t₀ hδ,
    eventually_mellin_quartic_buffer (c/(4*κ)) hK]
    with q Hphys Hmesh Hsmall Hquartic

  intro hq ec e e₀ hcenter hwin t d x₀

  obtain ⟨he,ht,htbound,hinv⟩ :=
    Hphys hq ec e hcenter hwin

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have hrel : |e/e₀-1| ≤ (M+1)*e₀^2 :=
    tempo_tuning_eps_relative
      he₀ (Hmesh hq) hcenter hwin

  have hs : e₀ < δ := Hsmall hq
  have h1 : e₀ ≤ 1 :=
    hs.le.trans (min_le_left _ _)
  have h2 : e₀ ≤ μ/(M+1) :=
    hs.le.trans (min_le_right _ _)

  have hsq : e₀^2 ≤ e₀ := by
    have H := mul_le_mul_of_nonneg_right h1 he₀.le
    nlinarith only [H]

  have hlin : (M+1)*e₀ ≤ μ := by
    simpa only [mul_comm] using (le_div_iff₀ hM₁).1 h2

  have hsmall : (M+1)*e₀^2 ≤ μ :=
    (mul_le_mul_of_nonneg_left hsq hM₁.le).trans hlin

  have hηrel :=
    hrel.trans (hsmall.trans (min_le_left η (1/2)))

  have hhalf :=
    abs_le.mp
      (hrel.trans (hsmall.trans (min_le_right η (1/2))))

  have hlo : 1/2 ≤ e/e₀ := by linarith only [hhalf.1]
  have hhi : e/e₀ ≤ 3/2 := by linarith only [hhalf.2]

  -- A7: exact identification of the physical parameter.
  have hE : tempoCommonEps q hq t = e := by
    change tempoPhysicalEps q hq t = e at hinv
    simpa only [tempoCommonEps,tempoPhysicalEps,one_div]
      using hinv

  have hD : tempoCommonD q hq t = d := by
    change 4*(q:ℝ)*tempoCommonEps q hq t = 4*(q:ℝ)*e
    rw [hE]

  -- B7: the quartic buffer applies at the actual positive time.
  have hX : 0 < Real.pi*Real.exp (4*t) :=
    mul_pos Real.pi_pos (Real.exp_pos _)

  have hExp : 1 ≤ Real.exp (4*t) := by
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [ht])

  have hπ : Real.pi ≤ Real.pi*Real.exp (4*t) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hExp Real.pi_pos.le

  have hbuf : c/(4*κ) ≤ (q:ℝ)*e^4 := by
    have H := Hquartic hq hX hπ
    change c/(4*κ) ≤ (q:ℝ)*(tempoCommonEps q hq t)^4 at H
    simpa only [hE] using H

  obtain ⟨hd,hx,hline,hroom⟩ :=
    tempo_commonLine_cubic_room hq he hc hκ hbuf

  have hline' : tempoCommonD q hq t*x₀ = c := by
    rw [hD]
    exact hline

  exact ⟨he,ht,htbound,hrel,hηrel,hlo,hhi,hE,hD,hd,hx,hline',
    by rw [hline']; exact hc,hroom⟩

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.tempo_physicalEps_ratio_bound
#print axioms Nuttall.DeficitII.tempo_tuning_eps_relative
#print axioms Nuttall.DeficitII.tempo_commonLine_cubic_room
#print axioms Nuttall.DeficitII.eventually_tempo_tuning_parameter_guards
