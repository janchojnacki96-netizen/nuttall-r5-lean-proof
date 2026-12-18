import Nuttall.DeficitIIFirstModeRawTails
import Nuttall.DeficitICauchyRayMellinFarField
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric MeasureTheory
open Nuttall.DeficitI

noncomputable section

set_option autoImplicit false

/-- Actual weighted first mode on each outward ray.
    Only the distant disks need a strip estimate. -/
theorem firstModeWeighted_rayData
    {q : ℕ} (hq : 0 < q)
    {d ε a b σ : ℝ}
    (hd : 144 ≤ d)
    (he : 0 < ε)
    (hb : 0 < b)
    (heM : ε*(|a|+1) ≤ 2)
    (hσ : σ = 1 ∨ σ = -1)
    (j : ℕ) (P : Polynomial ℂ) :
    let G := firstModeWeighted q j d ε P
    let o := cauchyD7VerticalPoint a (σ*b)
    ∃ T C : ℝ,
      CauchyRayFarFieldData
        (cauchyRayPhysicalDensity o σ I G)
        (fun s =>
          I*(deriv G
            (cauchySeparatedLine o ((σ:ℂ)*I) s)*
              ((σ:ℂ)*I)))
        T C := by

  intro G o

  let M := |a|+1
  let H := max (1:ℝ) (2*M)
  let T := 2*(H+1)
  let γ := cauchySeparatedLine o ((σ:ℂ)*I)

  have hM : 0 ≤ M := by unfold M; positivity
  have hH₁ : 1 ≤ H := le_max_left _ _
  have hH₂ : 2*M ≤ H := le_max_right _ _
  have hT : 1 ≤ T := by dsimp [T]; linarith

  have hd0 : 0 < d := by linarith

  obtain ⟨A,hA,hEst⟩ :=
    firstModeWeighted_highStrip
      hq hd he hM heM j P

  have hAnal :=
    firstModeWeighted_analyticOnNhd hd0 q j ε P

  have hcoords (s : ℝ) :
      (γ s).re = a ∧
      (γ s).im = σ*(b+s) := by
    constructor <;>
      simp [γ,o,cauchySeparatedLine,
        cauchyD7VerticalPoint,
        Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im] <;> ring

  have hImAbs (s : ℝ) (hs : 0 ≤ s) :
      |(γ s).im| = b+s := by
    rw [(hcoords s).2,abs_mul,
      abs_of_nonneg (add_nonneg hb.le hs)]
    rcases hσ with h|h <;> simp [h]

  have hγc : Continuous γ := by
    unfold γ cauchySeparatedLine
    fun_prop

  have hFc :
      ContinuousOn (fun s : ℝ => G (γ s)) (Ici 0) := by

    apply hAnal.continuousOn.comp
      hγc.continuousOn

    intro s hs

    apply Complex.mem_slitPlane_iff.mpr
    right

    have H₀ :
        0 < |(γ s).im| := by
      rw [hImAbs s hs]
      exact add_pos_of_pos_of_nonneg hb hs

    exact abs_pos.mp H₀

  have hDisk
      (s : ℝ) (hs : T < s)
      (z : ℂ) (hz : z ∈ closedBall (γ s) 1) :
      |z.re| ≤ M ∧
      1 ≤ |z.im| ∧
      2*M ≤ |z.im| ∧
      s/2 ≤ |z.im| := by

    have hsH : H+1 < s/2 := by
      dsimp [T] at hs
      linarith only [hs]

    have hs0 : 0 ≤ s := by linarith

    have hdist : ‖z-γ s‖ ≤ 1 := by
      simpa only [dist_eq_norm] using
        mem_closedBall.mp hz

    have hre : |z.re-a| ≤ 1 := by
      have H₀ :=
        (Complex.abs_re_le_norm (z-γ s)).trans hdist
      simpa only [Complex.sub_re,(hcoords s).1]
        using H₀

    have him : |(γ s).im-z.im| ≤ 1 := by
      have H₀ :=
        (Complex.abs_im_le_norm (z-γ s)).trans hdist
      simpa only [Complex.sub_im,abs_sub_comm]
        using H₀

    have htr := abs_add_le z.im ((γ s).im-z.im)

    rw [show z.im+((γ s).im-z.im) = (γ s).im
      by ring, hImAbs s hs0] at htr

    have hx : |z.re| ≤ M := by
      have H₀ := abs_add_le (z.re-a) a
      rw [sub_add_cancel] at H₀
      dsimp [M]
      linarith only [H₀,hre]

    refine ⟨hx,?_,?_,?_⟩ <;>
      linarith only [htr,him,hsH,hH₁,hH₂,hb]

  have hFdisk (s : ℝ) (hs : T < s) :
      AnalyticOnNhd ℂ G (closedBall (γ s) 1) := by

    apply hAnal.mono
    intro z hz

    apply Complex.mem_slitPlane_iff.mpr
    right

    exact abs_pos.mp
      (zero_lt_one.trans_le (hDisk s hs z hz).2.1)

  have hBdisk
      (s : ℝ) (hs : T < s)
      (z : ℂ) (hz : z ∈ closedBall (γ s) 1) :
      ‖G z‖ ≤ (4*A)/s^2 := by

    obtain ⟨hx,hy,hwide,hhalf⟩ :=
      hDisk s hs z hz

    have hs0 : 0 < s/2 := by linarith

    calc
      _ ≤ A/|z.im|^2 := hEst z hx hy hwide
      _ ≤ A/(s/2)^2 :=
        div_le_div_of_nonneg_left hA
          (by positivity)
          (pow_le_pow_left₀ hs0.le hhalf 2)
      _ = _ := by ring

  refine ⟨T, ‖I‖*max (4*A) ((4*A)/1), ?_⟩

  exact
    cauchyRayPhysicalDensity_farFieldData_of_disks
      (r := 1) (κ := I)
      hσ (by norm_num) hT (by positivity)
      hFc hFdisk hBdisk

/-- The existing one-ray D7 estimate, with the
    thresholds and constants existentially packed. -/
private theorem firstModeRay_farField_pack
    {o : ℂ} {σ T C : ℝ} {G : ℂ → ℂ}
    (hσ : σ = 1 ∨ σ = -1)
    (D : CauchyRayFarFieldData
      (cauchyRayPhysicalDensity o σ I G)
      (fun s =>
        I*(deriv G
          (cauchySeparatedLine o ((σ:ℂ)*I) s)*
            ((σ:ℂ)*I)))
      T C) :
    ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧
      ∀ w : ℂ, R ≤ ‖w‖ →
        w ∉ (cauchySeparatedLine o
          ((σ:ℂ)*I)) '' Ici 0 →
        ‖cauchySourceTransform cauchyRayMeasure
          (cauchySeparatedLine o ((σ:ℂ)*I))
          (cauchyRayPhysicalDensity o σ I G) w‖
            ≤ K/‖w‖ := by

  let R := 2*‖o‖+4*(T+1)

  let K :=
    8*(∫ s in Ioi 0,
      ‖cauchyRayPhysicalDensity o σ I G s‖) +
        (24+4*Real.pi)*C

  have hR : 0 < R := by
    unfold R
    have hT := D.T_nonneg
    positivity

  have hK : 0 ≤ K := by
    unfold K
    have hC := D.C_nonneg
    have hInt : 0 ≤ ∫ s in Ioi 0,
        ‖cauchyRayPhysicalDensity o σ I G s‖ :=
      integral_nonneg (fun _ => norm_nonneg _)
    positivity

  exact ⟨R,K,hR,hK,
    fun w hw hoff =>
      cauchySourceTransform_verticalRay_farField_absolute
        D hσ hw hoff⟩

/-- Both upward-oriented tails. The lower
    outward parametrization retains tangent +i
    through the established orientation lemma. -/
theorem firstModeWeighted_verticalTails_farField
    {q : ℕ} (hq : 0 < q)
    {d ε a b : ℝ}
    (hd : 144 ≤ d)
    (he : 0 < ε)
    (hb : 0 < b)
    (heM : ε*(|a|+1) ≤ 2)
    (j : ℕ) (P : Polynomial ℂ) :
    let G := firstModeWeighted q j d ε P
    ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧
      ∀ w : ℂ, R ≤ ‖w‖ →
        w ∉ cauchyD7VerticalRays a b →
        ‖cauchyD7UpwardVerticalTails a b G w‖
          ≤ K/‖w‖ := by

  intro G

  obtain ⟨TU,CU,DU⟩ :=
    firstModeWeighted_rayData
      hq hd he hb heM
      (σ := 1) (Or.inl rfl) j P

  obtain ⟨TD,CD,DD⟩ :=
    firstModeWeighted_rayData
      hq hd he hb heM
      (σ := -1) (Or.inr rfl) j P

  obtain ⟨RU,KU,hRU,hKU,hUpper⟩ :=
    firstModeRay_farField_pack (Or.inl rfl) DU

  obtain ⟨RD,KD,hRD,hKD,hLower⟩ :=
    firstModeRay_farField_pack (Or.inr rfl) DD

  refine ⟨max RU RD,
    ‖cauchyArcCauchyScale 1‖*(KU+KD),
    hRU.trans_le (le_max_left _ _),
    mul_nonneg (norm_nonneg _)
      (add_nonneg hKU hKD), ?_⟩

  intro w hw hoff

  have huRaw := hUpper w
    ((le_max_left RU RD).trans hw)
    (by
      intro H
      apply hoff
      left
      simpa only [one_mul,Complex.ofReal_one] using H)

  have hdRaw := hLower w
    ((le_max_right RU RD).trans hw)
    (by
      intro H
      apply hoff
      right
      simpa only [neg_one_mul,Complex.ofReal_neg,
        Complex.ofReal_one,neg_mul,one_mul] using H)

  obtain ⟨eU,eD⟩ :=
    cauchySourceTransform_upwardVerticalRay_pair
      a b G w

  have hu :
      ‖cauchyD7UpwardUpper a b G w‖ ≤ KU/‖w‖ := by
    simpa only [cauchyD7UpwardUpper,
      cauchyD7VerticalPoint,eU,
      Complex.ofReal_one,one_mul] using huRaw

  have hdn :
      ‖cauchyD7UpwardLower a b G w‖ ≤ KD/‖w‖ := by
    simpa only [cauchyD7UpwardLower,
      cauchyD7VerticalPoint,eD,neg_one_mul,
      Complex.ofReal_neg,Complex.ofReal_one,
      neg_mul,one_mul] using hdRaw

  rw [cauchyD7UpwardVerticalTails,norm_mul]

  calc
    _ ≤ ‖cauchyArcCauchyScale 1‖ *
          (KU/‖w‖+KD/‖w‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add hu hdn))
        (norm_nonneg _)
    _ = _ := by ring

end
end Nuttall.DeficitII
