import Nuttall.DeficitIISaddleGeometryDerivative
import Nuttall.DeficitIICentralParameterLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Metric Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Uniform stability of the actual signed
    endpoint at fixed lambda.

    Both physical saddles are supplied.
    Neither is independently selected. -/
theorem a48_local_endpoint_stability :

    ∃ r > 0,

    ∀ {e₁ e₂ lam : ℝ}
      (S₁ : TempoA16Saddle e₁ lam)
      (S₂ : TempoA16Saddle e₂ lam),

      0 ≤ e₁ →
      0 ≤ e₂ →

      dist (a18Parameters S₁) a18P0 < r →
      dist (a18Parameters S₂) a18P0 < r →

      |S₂.a-S₁.a| ≤ 3*|e₂-e₁| := by

  obtain ⟨a,ha,_,haD,r₀,hr₀,hD⟩ :=
    d19_physical_a_derivative

  -- D19's actual derivative is continuous.

  have hEval :
      ContinuousAt
        (fun p : ℝ × ℝ =>
          fderiv ℝ a p (1,0))
        (0,1) := by

    have H :
        ContinuousAt
          (fun D : (ℝ × ℝ) →L[ℝ] ℝ =>
            D (1,0))
          (fderiv ℝ a (0,1)) :=
      (ContinuousLinearMap.apply ℝ ℝ
        ((1,0):ℝ × ℝ)).continuous.continuousAt

    exact H.comp ha.fderiv.continuousAt

  have hEv :
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0,1),
        fderiv ℝ a p (1,0) < 3 :=
    hEval.eventually_lt
      continuousAt_const
      (by rw [haD]; norm_num)

  obtain ⟨r₁,hr₁,hBall⟩ :=
    Metric.mem_nhds_iff.mp
      (show
        {p : ℝ × ℝ |
          fderiv ℝ a p (1,0) < 3}
          ∈ 𝓝 (0,1) from hEv)

  let r := min (1/4:ℝ) (min r₀ r₁)

  have hr : 0 < r :=
    lt_min (by norm_num)
      (lt_min hr₀ hr₁)

  have hr0 : r ≤ r₀ :=
    (min_le_right _ _).trans
      (min_le_left _ _)

  have hr1 : r ≤ r₁ :=
    (min_le_right _ _).trans
      (min_le_right _ _)

  refine ⟨r,hr,?_⟩

  intro e₁ e₂ lam S₁ S₂
    he₁ he₂ hNear₁ hNear₂

  -- Extract the actual coordinates
  -- from the seven-dimensional A18 vector.

  have he₁r : e₁ < r := by

    have H :=
      (dist_pi_lt_iff hr).mp hNear₁
        (6:Fin 7)

    simpa [a18Parameters,a18P0,
      Real.dist_eq,abs_of_nonneg he₁]
      using H

  have he₂r : e₂ < r := by

    have H :=
      (dist_pi_lt_iff hr).mp hNear₂
        (6:Fin 7)

    simpa [a18Parameters,a18P0,
      Real.dist_eq,abs_of_nonneg he₂]
      using H

  have hLamDist : dist lam (1:ℝ) < r := by

    have H :=
      (dist_pi_lt_iff hr).mp hNear₁
        (5:Fin 7)

    simpa [a18Parameters,a18P0]
      using H

  have hLamAbs : |lam-1| < (1:ℝ)/4 := by

    rw [← Real.dist_eq]

    exact hLamDist.trans_le
      (min_le_left _ _)

  have hLam : 0 < lam := by
    linarith only [(abs_lt.mp hLamAbs).1]

  have hLamU : lam ≤ 4/3 := by
    linarith only [(abs_lt.mp hLamAbs).2]

  -- The entire segment at fixed lambda
  -- lies inside the SAME physical germ.

  let J := Icc (min e₁ e₂) (max e₁ e₂)

  have h₁ : e₁ ∈ J :=
    ⟨min_le_left _ _,le_max_left _ _⟩

  have h₂ : e₂ ∈ J :=
    ⟨min_le_right _ _,le_max_right _ _⟩

  have hMem (v : ℝ) (hv : v ∈ J) :
      (v,lam) ∈
        ball ((0,1):ℝ × ℝ) r := by

    have hv₀ : 0 ≤ v :=
      (le_min he₁ he₂).trans hv.1

    have hvr : v < r :=
      hv.2.trans_lt (max_lt he₁r he₂r)

    rw [mem_ball,Prod.dist_eq]

    exact max_lt
      (by simpa [Real.dist_eq,
        abs_of_nonneg hv₀] using hvr)
      hLamDist

  have hDer (v : ℝ) (hv : v ∈ J) :

      HasDerivAt
        (fun x : ℝ => a (x,lam))
        (fderiv ℝ a (v,lam) (1,0)) v ∧

      ‖fderiv ℝ a (v,lam) (1,0)‖ ≤ 3 := by

    obtain ⟨hd,hlo,_⟩ :=
      hD (v,lam)
        (ball_subset_ball hr0
          (hMem v hv))

    have hup :
        fderiv ℝ a (v,lam) (1,0) < 3 :=
      hBall
        (ball_subset_ball hr1
          (hMem v hv))

    have hn :
        0 ≤ fderiv ℝ a (v,lam) (1,0) := by
      linarith only [hlo]

    refine ⟨hd,?_⟩

    rw [Real.norm_eq_abs,abs_of_nonneg hn]

    exact hup.le

  -- Identify both supplied physical saddles
  -- with the actual germ D19.

  have hEq₁ : S₁.a = a (e₁,lam) :=
    (hD (e₁,lam)
      (ball_subset_ball hr0
        (hMem e₁ h₁))).2.2
          he₁ hLam hLamU S₁

  have hEq₂ : S₂.a = a (e₂,lam) :=
    (hD (e₂,lam)
      (ball_subset_ball hr0
        (hMem e₂ h₂))).2.2
          he₂ hLam hLamU S₂

  -- Mean value estimate on the fixed-lambda
  -- segment. No intermediate saddle choice.

  have H :=
    (convex_Icc (min e₁ e₂)
      (max e₁ e₂)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C:=3)
        (fun v hv =>
          (hDer v hv).1.hasDerivWithinAt)
        (fun v hv => (hDer v hv).2)
        h₁ h₂

  change
    ‖a (e₂,lam)-a (e₁,lam)‖ ≤
      3*‖e₂-e₁‖ at H

  rw [← hEq₂,← hEq₁] at H

  simpa only [Real.norm_eq_abs] using H

end
end Nuttall.DeficitII
