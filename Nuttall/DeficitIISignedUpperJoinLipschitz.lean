import Nuttall.DeficitIPhysicalChartInwardCollar
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.EndpointPositivity

noncomputable section

set_option autoImplicit false

/-- Common A26/A27 triangle core.
    Joining two intervals preserves the same
    Lipschitz constant, without a factor two. -/
theorem a27_two_interval_abs_bound
    {l j r K : ℝ} {f : ℝ → ℝ}
    (hlj : l ≤ j)
    (hjr : j ≤ r)

    (hLeft : ∀ x ∈ Icc l j,
      ∀ y ∈ Icc l j,
        |f y-f x| ≤ K*|y-x|)

    (hRight : ∀ x ∈ Icc j r,
      ∀ y ∈ Icc j r,
        |f y-f x| ≤ K*|y-x|) :

    ∀ x ∈ Icc l r,
      ∀ y ∈ Icc l r,
        |f y-f x| ≤ K*|y-x| := by

  have hOrdered
      (x : ℝ) (hx : x ∈ Icc l r)
      (y : ℝ) (hy : y ∈ Icc l r)
      (hxy : x ≤ y) :
      |f y-f x| ≤ K*|y-x| := by

    by_cases hyj : y ≤ j

    · exact hLeft
        x ⟨hx.1,hxy.trans hyj⟩
        y ⟨hy.1,hyj⟩

    by_cases hjx : j ≤ x

    · exact hRight
        x ⟨hjx,hx.2⟩
        y ⟨hjx.trans hxy,hy.2⟩

    have hxj : x ≤ j :=
      (lt_of_not_ge hjx).le

    have hjy : j ≤ y :=
      (lt_of_not_ge hyj).le

    have H₁ :=
      hLeft
        x ⟨hx.1,hxj⟩
        j ⟨hlj,le_rfl⟩

    have H₂ :=
      hRight
        j ⟨le_rfl,hjr⟩
        y ⟨hjy,hy.2⟩

    calc
      |f y-f x| ≤
          |f y-f j|+|f j-f x| :=
        abs_sub_le _ _ _
      _ ≤ K*|y-j|+K*|j-x| :=
        add_le_add H₂ H₁
      _ = K*|y-x| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hjy),
          abs_of_nonneg (sub_nonneg.mpr hxj),
          abs_of_nonneg (sub_nonneg.mpr hxy)]
        ring

  intro x hx y hy

  rcases le_total x y with H | H

  · exact hOrdered x hx y hy H

  · simpa only [
      abs_sub_comm (f x) (f y),
      abs_sub_comm x y] using
        hOrdered y hy x hx H

/-- Upper physical join.

    hPrior is the already established local
    Lipschitz estimate to the left of the switch,
    in particular the output of A26.

    The upper derivative bound is obtained
    directly from the actual certificate G.
    No reflected lower graph is constructed. -/
theorem a27_upper_join_lipschitz
    {a b θ η T mx my V B Y C : ℝ}
    {γ v w : ℝ → ℂ}

    (G : PhysicalInwardGraphCertificate
      γ v w (endpointPoint a b 1)
      1 T mx my V B)

    (hmx : 0 ≤ mx)
    (hmy : 0 < my)
    (hV : 0 < V)

    (hηG : η ≤ my*(T/2))
    (hbθ : 0 ≤ b*θ)
    (hOverlap : b*θ < η)

    (χ : ℝ → ℝ)

    (hAgree : ∀ t ∈ Ioo (b*θ) η,
      G.X t = χ (b-t))

    (hY : Y ≤ b-(b*θ+η)/2)

    (hPrior :
      ∀ x ∈ Icc Y (b-(b*θ+η)/2),
        ∀ y ∈ Icc Y (b-(b*θ+η)/2),
          |χ y-χ x| ≤
            max (V/my) C*|y-x|) :

    let d := (b*θ+η)/2
    let j := b-d

    let f := fun y : ℝ =>
      if y ≤ j then χ y else G.X (b-y)

    let K := max (V/my) C

    0 < K ∧

    ∀ x ∈ Icc Y b,
      ∀ y ∈ Icc Y b,
        |f y-f x| ≤ K*|y-x| := by

  intro d j f K

  have hd : d ∈ Ioo (b*θ) η := by
    dsimp [d]
    exact ⟨by linarith only [hOverlap],
      by linarith only [hOverlap]⟩

  have hd₀ : 0 ≤ d :=
    hbθ.trans hd.1.le

  have hjd : b-j = d := by
    dsimp [j]
    ring

  have hjb : j ≤ b := by
    linarith only [hjd,hd₀]

  have hYj : Y ≤ j := hY

  have hK : 0 < K :=
    (div_pos hV hmy).trans_le
      (le_max_left _ _)

  -- Actual equality at the upper switch,
  -- obtained from the open A23 overlap.

  have hAt : G.X (b-j) = χ j := by
    rw [hjd]
    exact hAgree d hd

  have hfL (y : ℝ) (hy : y ≤ j) :
      f y = χ y := by
    simp [f,hy]

  have hfR (y : ℝ) (hy : j ≤ y) :
      f y = G.X (b-y) := by

    by_cases H : y ≤ j

    · have E : y = j :=
        le_antisymm H hy

      rw [E]

      simpa [f] using hAt.symm

    · simp [f,H]

  -- Left side: retain exactly the
  -- previous estimate, including A26.

  have hLeft
      (x : ℝ) (hx : x ∈ Icc Y j)
      (y : ℝ) (hy : y ∈ Icc Y j) :
      |f y-f x| ≤ K*|y-x| := by

    rw [hfL y hy.2,hfL x hx.2]

    exact hPrior x hx y hy

  -- Right side: actual inward depths
  -- on the existing upper collar.

  have hDepth (z : ℝ)
      (hz : z ∈ Icc j b) :
      b-z ∈ Icc 0 (my*(T/2)) := by

    constructor

    · exact sub_nonneg.mpr hz.2

    · calc
        b-z ≤ d := by
          linarith only [hz.1,hjd]
        _ ≤ η := hd.2.le
        _ ≤ _ := hηG

  -- The genuine derivative bound of G.

  have hBound (t : ℝ)
      (ht : t ∈ Icc 0 (my*(T/2))) :
      ‖G.X₁ t‖ ≤ K := by

    have D := G.first t ht

    have hNonneg : 0 ≤ G.X₁ t :=
      (div_nonneg hmx hV.le).trans
        D.2.2.1

    rw [Real.norm_eq_abs,
      abs_of_nonneg hNonneg]

    exact D.2.2.2.trans
      (le_max_left _ _)

  have hRight
      (x : ℝ) (hx : x ∈ Icc j b)
      (y : ℝ) (hy : y ∈ Icc j b) :
      |f y-f x| ≤ K*|y-x| := by

    rw [hfR y hy.1,hfR x hx.1]

    have J :=
      (convex_Icc (0:ℝ) (my*(T/2))).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht =>
          (G.first t ht).1.hasDerivWithinAt)
        (fun t ht => hBound t ht)
        (hDepth x hx)
        (hDepth y hy)

    have H :
        |G.X (b-y)-G.X (b-x)| ≤
          K*|(b-y)-(b-x)| := by
      simpa only [Real.norm_eq_abs] using J

    rw [show (b-y)-(b-x) = x-y by ring,
      abs_sub_comm x y] at H

    exact H

  -- Reuse the common A26 triangle core.

  exact ⟨hK,
    a27_two_interval_abs_bound
      hYj hjb hLeft hRight⟩

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.a27_two_interval_abs_bound
#print axioms Nuttall.DeficitII.a27_upper_join_lipschitz
