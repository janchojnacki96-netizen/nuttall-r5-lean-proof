import Nuttall.DeficitIIFirstModeFixedSquareFromBandReceipts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology BigOperators Interval

noncomputable section

set_option autoImplicit false

private theorem sum_wall_primitive_differences :
    ∀ {m : ℕ} (F : Fin (m+1) → ℂ),
      (∑ i : Fin m, (F i.succ - F i.castSucc)) = F (Fin.last m) - F 0 := by
  intro m
  induction m with
  | zero => intro F; simp
  | succ m ih =>
      intro F
      rw [Fin.sum_univ_succ]
      change F ((0 : Fin (m+1)).succ) - F 0 +
        (∑ i : Fin m, (F i.succ.succ - F i.castSucc.succ)) =
          F ((Fin.last m).succ) - F 0
      rw [ih (fun i => F i.succ)]
      ring

/-- Fixed physical square: continuity on the two vertical walls already
implies the trimmed wall limit required by B87, without any contour
information at the horizontal joining heights. -/
theorem firstMode_fixed_square_wall_limit
    (H : ℂ → ℂ) (z : ℂ) {T : ℝ} (hT : 0 < T)
    (hz : -T < z.re ∧ z.re < T) {n : ℕ} (Y : Fin (n+2) → ℝ)
    (hBot : Y 0 = -T) (hTop : Y (Fin.last (n+1)) = T) (hY : StrictMono Y)
    (hWall : ∀ t∈Icc (-T) T,
      ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t)) :
    let W := fun w => H w/(w-z)
    let V := fun y => W (cartPoint T y)*I-W (cartPoint (-T) y)*I
    Tendsto (fun δ : ℝ => ∑ i : Fin (n+1),
      ∫ t in (Y i.castSucc+δ)..(Y i.succ-δ), V t)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t in (-T)..T, W (cartPoint T t)*I) -
        (∫ t in (-T)..T, W (cartPoint (-T) t)*I))) := by
  intro W V
  have hTT : -T ≤ T := by linarith
  have hCart (x : ℝ) : Continuous (cartPoint x) := by
    unfold cartPoint
    exact continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hCont (x : ℝ) (hx : x ≠ z.re)
      (h : ∀ t∈Icc (-T) T, ContinuousAt H (cartPoint x t)) :
      ContinuousOn (fun t => W (cartPoint x t)*I) (Icc (-T) T) := by
    have h0 : ContinuousOn (fun t => H (cartPoint x t)) (Icc (-T) T) :=
      fun t ht => (h t ht).comp_continuousWithinAt ((hCart x).continuousWithinAt)
    exact (h0.div ((hCart x).continuousOn.sub continuousOn_const)
      (fun t _ => sub_ne_zero.mpr (fun he => hx (by
        simpa only [cartPoint_re] using congrArg Complex.re he)))).mul continuousOn_const
  have hE := hCont T hz.2.ne' (fun t ht => (hWall t ht).2)
  have hW := hCont (-T) hz.1.ne (fun t ht => (hWall t ht).1)
  have hV : ContinuousOn V (Icc (-T) T) := hE.sub hW
  have hVi : IntegrableOn V (Icc (-T) T) volume := hV.integrableOn_Icc
  have hPc : ContinuousOn (fun x => ∫ t in (-T)..x, V t) (Icc (-T) T) := by
    rw [← uIcc_of_le hTT] at hVi ⊢
    exact intervalIntegral.continuousOn_primitive_interval hVi
  let P := fun x => ∫ t in (-T)..x, V t
  have hRange (i : Fin (n+2)) : Y i ∈ Icc (-T) T := by
    constructor
    · rw [← hBot]
      exact hY.monotone (Fin.zero_le i)
    · rw [← hTop]
      exact hY.monotone (Fin.le_last i)
  have hDiff {a b : ℝ} (ha : a ∈ Icc (-T) T) (hb : b ∈ Icc (-T) T) :
      (∫ t in a..b, V t) = P b - P a := by
    have hInt : IntervalIntegrable V volume (-T) T := hV.intervalIntegrable_of_Icc hTT
    have hav : IntervalIntegrable V volume (-T) a := hInt.mono_set (by rw [uIcc_of_le ha.1, uIcc_of_le hTT]; exact Icc_subset_Icc le_rfl ha.2)
    have hab : IntervalIntegrable V volume a b := hInt.mono_set (by rw [uIcc_of_le hTT]; exact uIcc_subset_Icc ha hb)
    have he := intervalIntegral.integral_add_adjacent_intervals hav hab
    change P a + (∫ t in a..b, V t) = P b at he
    linear_combination he
  have hSlab (i : Fin (n+1)) :
      Tendsto (fun δ : ℝ => ∫ t in (Y i.castSucc+δ)..(Y i.succ-δ), V t)
        (𝓝[>] (0:ℝ)) (𝓝 (P (Y i.succ) - P (Y i.castSucc))) := by
    have hgap : 0 < Y i.succ - Y i.castSucc :=
      sub_pos.mpr (hY (by exact Nat.lt_succ_self i.val))
    have hδ : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), δ ∈ Ioo 0 (Y i.succ-Y i.castSucc) :=
      Ioo_mem_nhdsGT hgap
    have hmem : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
        Y i.castSucc+δ ∈ Icc (-T) T ∧ Y i.succ-δ ∈ Icc (-T) T := by
      filter_upwards [hδ] with δ hd
      exact ⟨⟨by linarith only [(hRange i.castSucc).1,hd.1],
               by linarith only [(hRange i.succ).2,hd.2]⟩,
             ⟨by linarith only [(hRange i.castSucc).1,hd.2],
               by linarith only [(hRange i.succ).2,hd.1]⟩⟩
    have hId : Tendsto (fun v : ℝ => v) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
      nhdsWithin_le_nhds
    have hConstA : Tendsto (fun _ : ℝ => Y i.castSucc) (𝓝[>] (0:ℝ))
        (𝓝 (Y i.castSucc)) := tendsto_const_nhds
    have hConstB : Tendsto (fun _ : ℝ => Y i.succ) (𝓝[>] (0:ℝ))
        (𝓝 (Y i.succ)) := tendsto_const_nhds
    have ha : Tendsto (fun δ : ℝ => Y i.castSucc+δ) (𝓝[>] (0:ℝ))
        (𝓝[Icc (-T) T] (Y i.castSucc)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa only [add_zero] using
          hConstA.add hId,
        hmem.mono fun _ hh => hh.1⟩
    have hb : Tendsto (fun δ : ℝ => Y i.succ-δ) (𝓝[>] (0:ℝ))
        (𝓝[Icc (-T) T] (Y i.succ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa only [sub_zero] using
          hConstB.sub hId,
        hmem.mono fun _ hh => hh.2⟩
    have hpa : Tendsto P (𝓝[Icc (-T) T] (Y i.castSucc)) (𝓝 (P (Y i.castSucc))) :=
      hPc _ (hRange i.castSucc)
    have hpb : Tendsto P (𝓝[Icc (-T) T] (Y i.succ)) (𝓝 (P (Y i.succ))) :=
      hPc _ (hRange i.succ)
    have hd := (hpb.comp hb).sub (hpa.comp ha)
    apply hd.congr'
    exact hmem.mono (fun δ hh => (hDiff hh.1 hh.2).symm)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin (n+1))) (fun i _ => hSlab i)
  have hFull : (∑ i : Fin (n+1), (P (Y i.succ) - P (Y i.castSucc))) =
      (∫ t in (-T)..T, W (cartPoint T t)*I) -
        (∫ t in (-T)..T, W (cartPoint (-T) t)*I) := by
    rw [sum_wall_primitive_differences (fun i => P (Y i)), hBot, hTop]
    simp only [P,intervalIntegral.integral_same,sub_zero]
    exact intervalIntegral.integral_sub
      (hE.intervalIntegrable_of_Icc hTT) (hW.intervalIntegrable_of_Icc hTT)
  rw [hFull] at hsum
  exact hsum

end
end Nuttall.DeficitII
