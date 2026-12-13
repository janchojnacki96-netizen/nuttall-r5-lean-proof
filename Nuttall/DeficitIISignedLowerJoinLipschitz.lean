import Nuttall.DeficitIPhysicalChartInwardCollar
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.EndpointPositivity

noncomputable section

set_option autoImplicit false

/-- Convert the literal central phase derivative
    bounds into the horizontal graph slope bound. -/
theorem a26_central_slope_bound
    {D : ℂ} {m B₁ : ℝ}
    (hm : 0 < m)
    (hRe : m ≤ D.re)
    (hD : ‖D‖ ≤ B₁) :
    |D.im/D.re| ≤ B₁/m := by

  rw [abs_div,
    abs_of_pos (hm.trans_le hRe)]

  exact div_le_div₀
    ((norm_nonneg D).trans hD)
    ((Complex.abs_im_le_norm D).trans hD)
    hm hRe

/-- One Lipschitz estimate across the actual
    lower physical join.

    The left derivative bound comes from G.
    The right derivative bound is the local
    central graph receipt.

    No global cut geometry is assumed. -/
theorem a26_lower_join_lipschitz
    {a b θ η T mx my V B Y C : ℝ}
    {γ v w : ℝ → ℂ}

    (G : PhysicalInwardGraphCertificate
      γ v w (endpointPoint a b (-1))
      (-1) T mx my V B)

    (hmx : 0 ≤ mx)
    (hmy : 0 < my)
    (hV : 0 < V)

    (hηG : η ≤ my*(T/2))
    (hbθ : 0 ≤ b*θ)
    (hOverlap : b*θ < η)

    (χ χ₁ : ℝ → ℝ)

    (hAgree : ∀ t ∈ Ioo (b*θ) η,
      G.X t = χ (-b+t))

    (hY : -b+(b*θ+η)/2 ≤ Y)

    (hCentral : ∀ y ∈
        Icc (-b+(b*θ+η)/2) Y,
      HasDerivAt χ (χ₁ y) y ∧
      |χ₁ y| ≤ C) :

    let d := (b*θ+η)/2
    let j := -b+d

    let f := fun y : ℝ =>
      if y ≤ j then G.X (y+b) else χ y

    let K := max (V/my) C

    0 < K ∧

    ∀ x ∈ Icc (-b) Y,
      ∀ y ∈ Icc (-b) Y,
        |f y-f x| ≤ K*|y-x| := by

  intro d j f K

  let g := fun y : ℝ => G.X (y+b)

  have hd : d ∈ Ioo (b*θ) η := by
    dsimp [d]
    exact ⟨by linarith only [hOverlap],
      by linarith only [hOverlap]⟩

  have hd₀ : 0 ≤ d :=
    hbθ.trans hd.1.le

  have hjd : j+b = d := by
    dsimp [j]
    ring

  have hj₀ : -b ≤ j := by
    dsimp only [j]
    linarith only [hd₀]

  have hjY : j ≤ Y := hY

  have hK : 0 < K :=
    (div_pos hV hmy).trans_le
      (le_max_left _ _)

  -- The actual agreement at the switch.

  have hAt : g j = χ j := by
    change G.X (j+b) = χ j
    rw [hjd]
    exact hAgree d hd

  have hfL (y : ℝ) (hy : y ≤ j) :
      f y = g y := by
    simp [f,g,hy]

  have hfR (y : ℝ) (hy : j ≤ y) :
      f y = χ y := by
    by_cases H : y ≤ j
    · have E : y = j := le_antisymm H hy
      rw [E]
      simpa [f,g] using hAt
    · simp [f,H]

  -- Actual lower collar derivative in
  -- the physical height coordinate.

  have hLeftD (z : ℝ)
      (hz : z ∈ Icc (-b) j) :
      HasDerivAt g (G.X₁ (z+b)) z ∧
      ‖G.X₁ (z+b)‖ ≤ K := by

    have hzG : z+b ∈ Icc 0 (my*(T/2)) := by
      constructor
      · linarith only [hz.1]
      · calc
          z+b ≤ j+b :=
            by simpa only [add_comm] using add_le_add_right hz.2 b
          _ = d := hjd
          _ ≤ η := hd.2.le
          _ ≤ _ := hηG

    have D := G.first (z+b) hzG

    have hlin :
        HasDerivAt
          (fun y : ℝ => y+b) 1 z :=
      (hasDerivAt_id' z).add_const b

    have hNonneg : 0 ≤ G.X₁ (z+b) :=
      (div_nonneg hmx hV.le).trans D.2.2.1

    constructor

    · simpa only [g,Function.comp_def,mul_one]
        using D.1.comp z hlin

    · rw [Real.norm_eq_abs,
        abs_of_nonneg hNonneg]

      exact D.2.2.2.trans
        (le_max_left _ _)

  -- Left-side mean value estimate.

  have hLeft
      (x : ℝ) (hx : x ∈ Icc (-b) j)
      (y : ℝ) (hy : y ∈ Icc (-b) j) :
      |f y-f x| ≤ K*|y-x| := by

    rw [hfL y hy.2,hfL x hx.2]

    have J :=
      (convex_Icc (-b) j).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz =>
          (hLeftD z hz).1.hasDerivWithinAt)
        (fun z hz =>
          (hLeftD z hz).2)
        hx hy

    simpa only [Real.norm_eq_abs] using J

  -- Right-side mean value estimate.

  have hRight
      (x : ℝ) (hx : x ∈ Icc j Y)
      (y : ℝ) (hy : y ∈ Icc j Y) :
      |f y-f x| ≤ K*|y-x| := by

    rw [hfR y hy.1,hfR x hx.1]

    have J :=
      (convex_Icc j Y).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K)
        (fun z hz =>
          (hCentral z hz).1.hasDerivWithinAt)
        (fun z hz => by
          rw [Real.norm_eq_abs]
          exact (hCentral z hz).2.trans
            (le_max_right (V/my) C))
        hx hy

    simpa only [Real.norm_eq_abs] using J

  -- Ordered points: either the same side
  -- or the triangle through the join.

  have hOrdered
      (x : ℝ) (hx : x ∈ Icc (-b) Y)
      (y : ℝ) (hy : y ∈ Icc (-b) Y)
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

    have h₁ :=
      hLeft
        x ⟨hx.1,hxj⟩
        j ⟨hj₀,le_rfl⟩

    have h₂ :=
      hRight
        j ⟨le_rfl,hjY⟩
        y ⟨hjy,hy.2⟩

    calc
      |f y-f x| ≤
          |f y-f j|+|f j-f x| :=
        abs_sub_le _ _ _
      _ ≤ K*|y-j|+K*|j-x| :=
        add_le_add h₂ h₁
      _ = K*|y-x| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hjy),
          abs_of_nonneg (sub_nonneg.mpr hxj),
          abs_of_nonneg (sub_nonneg.mpr hxy)]
        ring

  -- Remove the ordering restriction.

  refine ⟨hK,?_⟩

  intro x hx y hy

  rcases le_total x y with H | H

  · exact hOrdered x hx y hy H

  · simpa only [
      abs_sub_comm (f x) (f y),
      abs_sub_comm x y] using
        hOrdered y hy x hx H

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.a26_central_slope_bound
#print axioms Nuttall.DeficitII.a26_lower_join_lipschitz
