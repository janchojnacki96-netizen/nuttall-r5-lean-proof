import Nuttall.DeficitIISignedEndpointMultiplier
import Mathlib.Tactic

namespace Nuttall.DeficitII

noncomputable section

set_option autoImplicit false

/-- Choose common collar and rectangle constants
    BEFORE applying the central bracket theorem.

    The same constants work for both signed
    endpoint cards and every physical saddle
    in the A19 box.

    No zero selector or global geometry
    is assumed. -/
theorem a34_physical_endpoint_compatibility
    {T mx my V τ : ℝ}
    (hT : 0 < T)
    (hmx : 0 < mx)
    (hmy : 0 < my)
    (hV : 0 < V)
    (hτ : 0 < τ) :

    let m := mx/V
    let L := V/my

    let η := min (1/2:ℝ)
      (min (my*(T/2))
        (τ^2/(2*(1+L))))

    let θ := η/6

    let ℓcap := min (1:ℝ) (m*θ/2)
    let Xmin := 1+L*η

    0 < m ∧ 0 < L ∧

    0 < η ∧ η ≤ 1/2 ∧
    η ≤ my*(T/2) ∧
    η ≤ τ^2/(2*(1+L)) ∧

    0 < θ ∧ θ < 1 ∧
    0 < ℓcap ∧

    ∀ {e lam ℓ X : ℝ}
      (S : TempoA16Saddle e lam),

      e ≤ 1 →
      384*|S.a| ≤ e →

      -- Actual A32 bracket outputs.
      0 < ℓ →
      ℓ ≤ ℓcap →
      |S.a| ≤ ℓ/2 →
      Xmin < X →

      -- Exactly the missing A28 guards.
      η ≤ S.b ∧
      S.b*θ < η ∧
      S.a ≤ ℓ ∧
      ℓ ≤ S.a+m*(S.b*θ) ∧
      S.a+L*η ≤ X := by

  intro m L η θ ℓcap Xmin

  have hm : 0 < m :=
    div_pos hmx hV

  have hL : 0 < L :=
    div_pos hV hmy

  have hη : 0 < η := by
    change 0 < min (1/2:ℝ)
      (min (my*(T/2))
        (τ^2/(2*(1+L))))

    exact lt_min
      (by norm_num)
      (lt_min
        (mul_pos hmy (half_pos hT))
        (div_pos (sq_pos_of_pos hτ)
          (by positivity)))

  have hηhalf : η ≤ 1/2 :=
    min_le_left _ _

  have hηG : η ≤ my*(T/2) :=
    (min_le_right _ _).trans
      (min_le_left _ _)

  have hηr : η ≤ τ^2/(2*(1+L)) :=
    (min_le_right _ _).trans
      (min_le_right _ _)

  have hθ : 0 < θ :=
    div_pos hη (by norm_num)

  have hθ1 : θ < 1 := by
    change η/6 < 1
    linarith only [hηhalf]

  have hcap : 0 < ℓcap :=
    lt_min zero_lt_one
      (half_pos (mul_pos hm hθ))

  refine ⟨hm,hL,hη,hηhalf,hηG,hηr,
    hθ,hθ1,hcap,?_⟩

  intro e lam ℓ X S he1 hbudget
    hℓ hℓcap ha hX

  -- The actual physical A19 parameter box.

  obtain ⟨haBox,_,_,hb1,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hηb : η ≤ S.b :=
    hηhalf.trans
      ((by norm_num : (1/2:ℝ) ≤ 1).trans hb1)

  -- The common open overlap is nonempty.

  have hθeq : θ = η/6 := rfl

  have hBθ : S.b*θ ≤ 3*θ :=
    mul_le_mul_of_nonneg_right hb3 hθ.le

  have hOverlap : S.b*θ < η := by
    linarith only [hBθ,hθeq,hη]

  -- The left anchor is strictly positive
  -- and to the right of the signed tip.

  have haℓ : S.a ≤ ℓ := by
    linarith only [(abs_le.mp ha).2,hℓ]

  -- The key common lower-anchor budget.

  have hcapM : ℓ ≤ m*θ/2 :=
    hℓcap.trans (min_le_right _ _)

  have hθb : θ ≤ S.b*θ := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hb1 hθ.le

  have hMult : m*θ ≤ m*(S.b*θ) :=
    mul_le_mul_of_nonneg_left hθb hm.le

  have hLower :
      ℓ ≤ S.a+m*(S.b*θ) := by
    linarith only [
      hcapM,hMult,hℓ,(abs_le.mp ha).1]

  -- The right anchor contains both
  -- genuine physical endpoint graphs.

  have hX' : 1+L*η < X := hX

  have hUpper : S.a+L*η ≤ X := by
    linarith only [(abs_le.mp haBox).2,hX']

  exact ⟨hηb,hOverlap,haℓ,hLower,hUpper⟩

end
end Nuttall.DeficitII
