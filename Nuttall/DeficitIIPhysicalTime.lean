import Nuttall.DeficitIPhaseParameters
import Nuttall.DeficitIICentralScale
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Tempo.tex §§9–10: exact real time coordinate and its uniform
cubic-neighbourhood bound. No differentiability of Lambert W is used. -/
namespace Nuttall.DeficitII

open Filter Set
open scoped Topology

noncomputable section

/-- The actual positive Lambert branch at the physical argument t. -/
def tempoPhysicalW (q : ℕ) (hq : 0 < q) (t : ℝ) : ℝ :=
  Nuttall.DeficitI.mellinW q (Real.pi * Real.exp (4*t)) hq
    (mul_pos Real.pi_pos (Real.exp_pos _))

def tempoPhysicalEps (q : ℕ) (hq : 0 < q) (t : ℝ) : ℝ :=
  1 / tempoPhysicalW q hq t

/-- Exact inverse coordinate, on the positive epsilon half-line. -/
def tempoPhysicalTime (q : ℕ) (ε : ℝ) : ℝ :=
  (Real.log (q : ℝ) + 5/4 - Real.log (4*Real.pi) -
    1/ε - Real.log (1/ε))/4

theorem tempo_physicalW_pos (q : ℕ) (hq : 0 < q) (t : ℝ) :
    0 < tempoPhysicalW q hq t :=
  (Nuttall.DeficitI.mellinW_spec hq
    (mul_pos Real.pi_pos (Real.exp_pos (4*t)))).1

theorem tempo_physicalEps_pos (q : ℕ) (hq : 0 < q) (t : ℝ) :
    0 < tempoPhysicalEps q hq t :=
  one_div_pos.mpr (tempo_physicalW_pos q hq t)

/-- Logarithm of the exact Lambert equation, with the physical X. -/
theorem tempo_physicalW_log_eq (q : ℕ) (hq : 0 < q) (t : ℝ) :
    tempoPhysicalW q hq t + Real.log (tempoPhysicalW q hq t) =
      Real.log (q : ℝ) + tempoLambertOffset t := by
  let W := tempoPhysicalW q hq t
  have hw : 0 < W := tempo_physicalW_pos q hq t
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have h4π : 0 < (4 : ℝ)*Real.pi :=
    mul_pos (by norm_num) Real.pi_pos
  have hnum := mul_pos (Real.exp_pos (5/4)) hqR
  have hden := mul_pos h4π (Real.exp_pos (4*t))
  have he := (Nuttall.DeficitI.mellinW_spec hq
    (mul_pos Real.pi_pos (Real.exp_pos (4*t)))).2
  change W * Real.exp W = Real.exp (5/4) * (q : ℝ) /
    (4*(Real.pi*Real.exp (4*t))) at he
  have H := congrArg Real.log he
  rw [show (4 : ℝ)*(Real.pi*Real.exp (4*t)) =
    (4*Real.pi)*Real.exp (4*t) by ring] at H
  rw [Real.log_mul hw.ne' (Real.exp_pos W).ne', Real.log_exp,
    Real.log_div hnum.ne' hden.ne',
    Real.log_mul (Real.exp_pos (5/4)).ne' hqR.ne', Real.log_exp,
    Real.log_mul h4π.ne' (Real.exp_pos (4*t)).ne',
    Real.log_exp] at H
  change W + Real.log W = Real.log (q : ℝ) + tempoLambertOffset t
  unfold tempoLambertOffset
  linarith only [H]

theorem tempo_physicalTime_at_mellinEps
    (q : ℕ) (hq : 0 < q) (t : ℝ) :
    tempoPhysicalTime q (tempoPhysicalEps q hq t) = t := by
  have hi : 1 / tempoPhysicalEps q hq t =
      tempoPhysicalW q hq t := by
    simp [tempoPhysicalEps, one_div]
  have H := tempo_physicalW_log_eq q hq t
  unfold tempoPhysicalTime
  rw [hi]
  unfold tempoLambertOffset at H
  linarith only [H]

/-- The converse uses strict monotonicity of w + log w on w > 0. -/
theorem tempo_mellinEps_at_physicalTime
    (q : ℕ) (hq : 0 < q)
    {ε : ℝ} (hε : 0 < ε) :
    tempoPhysicalEps q hq (tempoPhysicalTime q ε) = ε := by
  let t := tempoPhysicalTime q ε
  let W := tempoPhysicalW q hq t
  have hw : 0 < W := tempo_physicalW_pos q hq t
  have H := tempo_physicalW_log_eq q hq t
  change W + Real.log W =
    Real.log (q : ℝ) + tempoLambertOffset t at H
  have heq : W + Real.log W = 1/ε + Real.log (1/ε) := by
    dsimp only [t, tempoPhysicalTime, tempoLambertOffset] at H
    linarith only [H]
  have hW : W = 1/ε := by
    rcases lt_trichotomy W (1/ε) with h | h | h
    · have hlog := Real.log_le_log hw h.le
      linarith only [h, hlog, heq]
    · exact h
    · have hlog := Real.log_le_log (one_div_pos.mpr hε) h.le
      linarith only [h, hlog, heq]
  change 1/W = ε
  rw [hW]
  simp [one_div]

/-- The actual central argument and the exact central rank use the same W. -/
theorem tempo_central_time_scale
    (q : ℕ) (hq : 0 < q) (t₀ : ℝ)
    {R u h lam : ℝ} (hR : 0 < R)
    (hu : u = R-h) (ha : u = h)
    (hk : h = lam*R/(2+tempoPhysicalEps q hq t₀*R))
    (hE : 2/R =
      1+tempoPhysicalEps q hq t₀*
        (Real.log u+1-tempoSaddleC)) :
    tempoPhysicalTime q (tempoPhysicalEps q hq t₀) = t₀ ∧
      0 < tempoPhysicalW q hq t₀+
        Real.log u+1-tempoSaddleC ∧
      lam = 1+1/(tempoPhysicalW q hq t₀+
        Real.log u+1-tempoSaddleC) := by
  exact ⟨tempo_physicalTime_at_mellinEps q hq t₀,
    tempo_central_scale (W := tempoPhysicalW q hq t₀)
      (ε := tempoPhysicalEps q hq t₀)
      (tempo_physicalW_pos q hq t₀)
      hR rfl hu ha hk hE⟩

/-- Ordered secant estimate; only the lower epsilon bound is needed. -/
private theorem tempo_time_ordered_diff
    (q : ℕ) {e₀ a b : ℝ}
    (he₀ : 0 < e₀) (ha : e₀/2 ≤ a) (hab : a ≤ b) :
    0 ≤ tempoPhysicalTime q b-tempoPhysicalTime q a ∧
    tempoPhysicalTime q b-tempoPhysicalTime q a ≤
      (1/e₀^2+1/(2*e₀))*(b-a) := by
  have ha0 : 0 < a := (half_pos he₀).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hdiff : 0 ≤ b-a := sub_nonneg.mpr hab
  have hprod : (e₀/2)^2 ≤ a*b := by
    rw [pow_two]
    exact mul_le_mul ha (ha.trans hab)
      (half_pos he₀).le ha0.le
  have hinv : 1/a-1/b = (b-a)/(a*b) := by
    field_simp [ha0.ne', hb0.ne'] <;> ring
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hlog
  have hlog' : Real.log b-Real.log a ≤ (b-a)/a := by
    rw [sub_div, div_self ha0.ne']
    exact hlog
  have hInvBound :
      (b-a)/(a*b) ≤ (b-a)/((e₀/2)^2) :=
    div_le_div_of_nonneg_left hdiff (by positivity) hprod
  have hLogBound :
      (b-a)/a ≤ (b-a)/(e₀/2) :=
    div_le_div_of_nonneg_left hdiff (half_pos he₀) ha
  have ht :
      tempoPhysicalTime q b-tempoPhysicalTime q a =
        ((b-a)/(a*b)+(Real.log b-Real.log a))/4 := by
    unfold tempoPhysicalTime
    rw [Real.log_div one_ne_zero hb0.ne',
      Real.log_div one_ne_zero ha0.ne',
      Real.log_one, ← hinv]
    ring
  rw [ht]
  constructor
  · exact div_nonneg
      (add_nonneg
        (div_nonneg hdiff (mul_nonneg ha0.le hb0.le))
        (sub_nonneg.mpr (Real.log_le_log ha0 hab)))
      (by norm_num)
  · calc
      _ ≤ ((b-a)/((e₀/2)^2)+(b-a)/(e₀/2))/4 :=
        div_le_div_of_nonneg_right
          (add_le_add hInvBound (hlog'.trans hLogBound))
          (by norm_num)
      _ = _ := by field_simp [he₀.ne'] <;> ring

/-- Uniform two-point bound on the positive central interval. -/
theorem tempo_physicalTime_diff_le
    (q : ℕ) {e₀ a b : ℝ}
    (he₀ : 0 < e₀) (ha : a ∈ Icc (e₀/2) (2*e₀))
    (hb : b ∈ Icc (e₀/2) (2*e₀)) :
    |tempoPhysicalTime q a-tempoPhysicalTime q b| ≤
      (1/e₀^2+1/(2*e₀))*|a-b| := by
  rcases le_total a b with hab | hba
  · obtain ⟨hn, hu⟩ :=
      tempo_time_ordered_diff q he₀ ha.1 hab
    rw [abs_sub_comm
      (tempoPhysicalTime q a) (tempoPhysicalTime q b),
      abs_of_nonneg hn,
      abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hu
  · obtain ⟨hn, hu⟩ :=
      tempo_time_ordered_diff q he₀ hb.1 hba
    rw [abs_of_nonneg hn,
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hu

/-- Explicit cubic-to-linear transfer, including positivity of epsilon. -/
theorem tempo_physicalTime_cubic_bound
    (q : ℕ) {e₀ ε M : ℝ}
    (he₀ : 0 < e₀) (he₁ : e₀ ≤ 1) (hM : 0 ≤ M)
    (hsmall : M*e₀^2 ≤ 1/2)
    (hclose : |ε-e₀| ≤ M*e₀^3) :
    0 < ε ∧
      |tempoPhysicalTime q ε-tempoPhysicalTime q e₀| ≤
        (3/2)*M*e₀ := by
  have hhalf : M*e₀^3 ≤ e₀/2 := by
    have H := mul_le_mul_of_nonneg_right hsmall he₀.le
    nlinarith only [H]
  have ha := abs_le.mp (hclose.trans hhalf)
  have hε : ε ∈ Icc (e₀/2) (2*e₀) :=
    ⟨by linarith only [ha.1],
      by linarith only [ha.2,he₀]⟩
  have hcenter : e₀ ∈ Icc (e₀/2) (2*e₀) :=
    ⟨by linarith only [he₀], by linarith only [he₀]⟩
  refine ⟨(half_pos he₀).trans_le hε.1, ?_⟩
  calc
    _ ≤ (1/e₀^2+1/(2*e₀))*|ε-e₀| :=
      tempo_physicalTime_diff_le q he₀ hε hcenter
    _ ≤ (1/e₀^2+1/(2*e₀))*(M*e₀^3) :=
      mul_le_mul_of_nonneg_left hclose (by positivity)
    _ = M*e₀+M*e₀^2/2 := by
      field_simp [he₀.ne'] <;> ring
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_right he₁
        (mul_nonneg hM he₀.le)
      nlinarith only [H]

/-- The actual central epsilon tends to zero, in threshold form, directly
from the exact equation. This avoids dependent functions at q=0. -/
theorem eventually_tempo_physicalEps_small
    (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      tempoPhysicalEps q hq t₀ < δ := by
  let K := 1/δ
  have hLog :
      Tendsto (fun q : ℕ => Real.log (q : ℝ))
        atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually
    (eventually_gt_atTop
      (K+Real.log K-tempoLambertOffset t₀))] with q H
  intro hq
  let W := tempoPhysicalW q hq t₀
  have hw : 0 < W := tempo_physicalW_pos q hq t₀
  have he := tempo_physicalW_log_eq q hq t₀
  change W+Real.log W =
    Real.log (q : ℝ)+tempoLambertOffset t₀ at he
  change K+Real.log K-tempoLambertOffset t₀ <
    Real.log (q : ℝ) at H
  have hK : K < W := by
    by_contra! hbad
    have hlog := Real.log_le_log hw hbad
    linarith only [hbad,hlog,he,H]
  change 1/W < δ
  apply (div_lt_iff₀ hw).2
  have h := (div_lt_iff₀ hδ).1
    (show 1/δ < W from hK)
  simpa only [mul_comm] using h

/-- Uniform eventual transfer of every cubic perturbation to positive
physical time; the inverse identity retains the actual epsilon. -/
theorem eventually_tempo_physical_tuning
    (t₀ M : ℝ) (ht₀ : 0 < t₀) (hM : 0 ≤ M) :
    ∀ᶠ q : ℕ in atTop, ∀ (hq : 0 < q) (ε : ℝ),
      let e₀ := tempoPhysicalEps q hq t₀
      |ε-e₀| ≤ M*e₀^3 →
        0 < ε ∧ 0 < tempoPhysicalTime q ε ∧
        |tempoPhysicalTime q ε-t₀| ≤ (3/2)*M*e₀ ∧
        tempoPhysicalEps q hq (tempoPhysicalTime q ε) = ε := by
  have hM1 : 0 < M+1 := by linarith only [hM]
  let δ : ℝ :=
    min 1 (min (1/(2*(M+1))) (t₀/(3*(M+1))))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min zero_lt_one
      (lt_min (by positivity) (by positivity))
  filter_upwards [
    eventually_tempo_physicalEps_small t₀ hδ] with q H
  intro hq ε
  dsimp only
  intro hclose
  let e₀ := tempoPhysicalEps q hq t₀
  have he₀ : 0 < e₀ := tempo_physicalEps_pos q hq t₀
  have heδ : e₀ < δ := H hq
  have he₁ : e₀ ≤ 1 :=
    heδ.le.trans (min_le_left _ _)
  have heA : e₀ < 1/(2*(M+1)) :=
    heδ.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have heB : e₀ < t₀/(3*(M+1)) :=
    heδ.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  have hA :=
    (lt_div_iff₀ (show 0 < 2*(M+1) by positivity)).1 heA
  have hB :=
    (lt_div_iff₀ (show 0 < 3*(M+1) by positivity)).1 heB
  have hsmall : M*e₀^2 ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_right he₁
      (mul_nonneg hM he₀.le)
    nlinarith only [hh,hA,he₀]
  have htime : (3/2)*M*e₀ < t₀ := by
    nlinarith only [hB,he₀,ht₀]
  obtain ⟨hε,hbound⟩ :=
    tempo_physicalTime_cubic_bound q he₀ he₁ hM hsmall
      (show |ε-e₀| ≤ M*e₀^3 from hclose)
  have hcenter : tempoPhysicalTime q e₀ = t₀ :=
    tempo_physicalTime_at_mellinEps q hq t₀
  rw [hcenter] at hbound
  have htpos : 0 < tempoPhysicalTime q ε := by
    linarith only [(abs_le.mp hbound).1,htime]
  exact ⟨hε,htpos,hbound,
    tempo_mellinEps_at_physicalTime q hq hε⟩

/-- The fixed D3 tuning radius 10/q is eventually at most e₀³. -/
theorem eventually_tempo_mesh_le_cubic (t₀ : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      10/(q : ℝ) ≤ (tempoPhysicalEps q hq t₀)^3 := by
  have hLog :
      Tendsto (fun q : ℕ => Real.log (q : ℝ))
        atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hCube :
      Tendsto (fun q : ℕ => Real.log (q : ℝ)^3/(q : ℝ))
        atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 3))
      .tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [
    hLog.eventually
      (eventually_ge_atTop (max 1 (tempoLambertOffset t₀))),
    (tendsto_order.1 hCube).2 (1/80) (by norm_num)]
    with q H hsmall
  intro hq
  let W := tempoPhysicalW q hq t₀
  have hw : 0 < W := tempo_physicalW_pos q hq t₀
  have he := tempo_physicalW_log_eq q hq t₀
  change W+Real.log W =
    Real.log (q : ℝ)+tempoLambertOffset t₀ at he
  have hL : 1 ≤ Real.log (q : ℝ) :=
    (le_max_left _ _).trans H
  have hC : tempoLambertOffset t₀ ≤ Real.log (q : ℝ) :=
    (le_max_right _ _).trans H
  have hWup : W ≤ 2*Real.log (q : ℝ) := by
    by_cases h : 1 ≤ W
    · linarith only [he,hC,Real.log_nonneg h]
    · linarith only [hL,lt_of_not_ge h]
  have hW3 := pow_le_pow_left₀ hw.le hWup 3
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hS := (div_lt_iff₀ hqR).1 hsmall
  have h10 : 10*W^3 ≤ (q : ℝ) := by
    nlinarith only [hW3,hS]
  change 10/(q : ℝ) ≤ (1/W)^3
  rw [div_pow, one_pow]
  apply (le_div_iff₀ (pow_pos hw 3)).2
  calc
    10/(q : ℝ)*W^3 = (10*W^3)/(q : ℝ) := by ring
    _ ≤ 1 := (div_le_iff₀ hqR).2
      (by simpa only [one_mul] using h10)

/-- Direct adapter for both points of D3, uniformly on its closed window. -/
theorem eventually_tempo_tuning_window_physical
    (t₀ M : ℝ) (ht₀ : 0 < t₀) (hM : 0 ≤ M) :
    ∀ᶠ q : ℕ in atTop, ∀ (hq : 0 < q) (center ε : ℝ),
      let e₀ := tempoPhysicalEps q hq t₀
      |center-e₀| ≤ M*e₀^3 →
      ε ∈ Icc (center-10/(q : ℝ)) (center+10/(q : ℝ)) →
        0 < ε ∧ 0 < tempoPhysicalTime q ε ∧
        |tempoPhysicalTime q ε-t₀| ≤ (3/2)*(M+1)*e₀ ∧
        tempoPhysicalEps q hq (tempoPhysicalTime q ε) = ε := by
  have hM1 : 0 ≤ M+1 := by linarith only [hM]
  filter_upwards [
    eventually_tempo_physical_tuning t₀ (M+1) ht₀ hM1,
    eventually_tempo_mesh_le_cubic t₀] with q H hmesh
  intro hq center ε
  dsimp only
  intro hcenter hwin
  let e₀ := tempoPhysicalEps q hq t₀
  have hmove : |ε-center| ≤ 10/(q : ℝ) :=
    abs_le.mpr ⟨by linarith only [hwin.1],
      by linarith only [hwin.2]⟩
  have hclose : |ε-e₀| ≤ (M+1)*e₀^3 := by
    calc
      _ = |(ε-center)+(center-e₀)| := by
        congr 1 <;> ring
      _ ≤ |ε-center|+|center-e₀| := abs_add_le _ _
      _ ≤ e₀^3+M*e₀^3 :=
        add_le_add (hmove.trans (hmesh hq)) hcenter
      _ = _ := by ring
  exact H hq ε hclose

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.tempo_physicalW_log_eq
#print axioms Nuttall.DeficitII.tempo_physicalTime_at_mellinEps
#print axioms Nuttall.DeficitII.tempo_mellinEps_at_physicalTime
#print axioms Nuttall.DeficitII.tempo_central_time_scale
#print axioms Nuttall.DeficitII.tempo_physicalTime_diff_le
#print axioms Nuttall.DeficitII.tempo_physicalTime_cubic_bound
#print axioms Nuttall.DeficitII.eventually_tempo_physicalEps_small
#print axioms Nuttall.DeficitII.eventually_tempo_physical_tuning
#print axioms Nuttall.DeficitII.eventually_tempo_mesh_le_cubic
#print axioms Nuttall.DeficitII.eventually_tempo_tuning_window_physical
