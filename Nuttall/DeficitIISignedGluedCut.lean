import Nuttall.DeficitIISignedUniformCommonCutData
import Nuttall.DeficitIISignedSharedSelector
import Nuttall.DeficitIISignedCentralSlope
import Nuttall.DeficitIISignedSharedLipschitz
import Nuttall.DeficitIISignedGluedCutReflection
import Nuttall.DeficitIISignedGluedCutDerivative
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraphRegular

noncomputable section

set_option autoImplicit false

abbrev D68CutTail (regular : Bool) (b : ℝ) (f : ℝ → ℝ)
    (P : Prop) : Prop :=
  match regular with
  | false => P
  | true => P ∧ (∀ y ∈ Icc (-b) b, f (-y) = f y) ∧
      (∀ y ∈ Ioo (-b) b, HasDerivAt f (deriv f y) y)

/-- Uniform actual glued signed cut.

    A41 produces all three physical pieces.
    A28 identifies their literal zero levels.
    A30 supplies the central derivative.
    A29 bounds the SAME glued selector.

    No global graph, zero level or
    Lipschitz hypothesis is imposed. -/
abbrev A42SignedCutReceipt (regular : Bool) : Prop :=

    ∃ T mx my V B τ η θ ℓ X ρ : ℝ,

    let m := mx/V
    let L := V/my
    let m₀ := ℓ^2/(3*(X^2+9))
    let δ := min ℓ (1/2:ℝ)
    let C := ((X+7)*(3/δ))/m₀
    let Kstar := max L C

    0 < T ∧ 0 < mx ∧
    0 < my ∧ 0 < V ∧ 0 < B ∧

    0 < τ ∧ 0 < η ∧
    η ≤ my*(T/2) ∧
    η ≤ τ^2/(2*(1+L)) ∧

    0 < θ ∧ θ < 1 ∧
    0 < ℓ ∧ ℓ < X ∧
    0 < ρ ∧ 0 < Kstar ∧

    ∀ {e lam : ℝ}
      (S : TempoA16Saddle e lam),

      0 ≤ e →
      e ≤ 1 →
      384*|S.a| ≤ e →
      dist (a18Parameters S) a18P0 < ρ →

      η ≤ S.b ∧ S.b*θ < η ∧

      ∃ (γlo vlo wlo γhi vhi whi : ℝ → ℂ),

      ∃ Glo : PhysicalInwardGraphCertificate
        γlo vlo wlo
        (endpointPoint S.a S.b (-1))
        (-1) T mx my V B,

      ∃ Ghi : PhysicalInwardGraphCertificate
        γhi vhi whi
        (endpointPoint S.a S.b 1)
        1 T mx my V B,

      let χ := a33CentralGraph S ℓ X
      let d := (S.b*θ+η)/2

      let f :=
        a28SharedSelector S.b d Glo.X Ghi.X χ

      -- Actual endpoint receipts.

      (∀ t ∈ Icc 0 η,
        S.a+m*t ≤ Glo.X t ∧
        Glo.X t ≤ S.a+L*t ∧
        boundaryRePhase
          S.a S.b S.u S.h S.R lam e
          (Glo.X t) (-S.b+t) = 0) ∧

      (∀ t ∈ Icc 0 η,
        S.a+m*t ≤ Ghi.X t ∧
        Ghi.X t ≤ S.a+L*t ∧
        boundaryRePhase
          S.a S.b S.u S.h S.R lam e
          (Ghi.X t) (S.b-t) = 0) ∧

      -- Exact identification on all pieces.

      (∀ t ∈ Ico 0 η,
        f (-S.b+t) = Glo.X t ∧
        f (S.b-t) = Ghi.X t) ∧

      EqOn f χ
        (Ioo (-(S.b*(1-θ)))
             (S.b*(1-θ))) ∧

      f (-S.b) = S.a ∧
      f S.b = S.a ∧

      -- Literal zero on the WHOLE closed cut.

      (∀ y ∈ Icc (-S.b) S.b,
        f y ∈ Icc S.a X ∧
        boundaryRePhase
          S.a S.b S.u S.h S.R lam e
          (f y) y = 0) ∧

      -- Lipschitz bound for exactly the SAME f.

      D68CutTail regular S.b f
        (∀ x ∈ Icc (-S.b) S.b, ∀ y ∈ Icc (-S.b) S.b,
          |f y-f x| ≤ Kstar*|y-x|)

theorem a42_uniform_glued_signed_cut_core (regular : Bool) :
    A42SignedCutReceipt regular := by

  -- A41: all constants and actual producers.

  obtain ⟨r,hr,s,hs,dlo,hlo,dhi,hhi,
    K,hK,τ,hτ,hτr,
    hT,hmx,hmy,hV,hB,
    hm,hL,hη,hηhalf,hηG,hηr,
    hθ,hθ1,hcap,
    ℓ,X,ρ,hℓ,hℓcap,hℓX,hXmin,
    hρ,hρℓ,hData⟩ :=
    a41_uniform_common_cut_data

  let μ : ℝ := 1/486
  let T := physicalInwardRadius s dlo dhi K μ
  let B := physicalInwardAccel dlo K

  let mx := μ*dhi⁻¹/2
  let my := dhi⁻¹/4
  let V := ((8/9)*dlo)⁻¹

  let η := min (1/2:ℝ)
    (min (my*(T/2))
      (τ^2/(2*(1+V/my))))

  let θ := η/6

  refine ⟨T,mx,my,V,B,τ,η,θ,ℓ,X,ρ,?_⟩

  intro m L m₀ δ C Kstar

  have hm₀ : 0 < m₀ := by
    unfold m₀
    positivity

  have hKstar : 0 < Kstar :=
    hL.trans_le (le_max_left _ _)

  refine ⟨hT,hmx,hmy,hV,hB,
    hτ,hη,hηG,hηr,
    hθ,hθ1,hℓ,hℓX,hρ,hKstar,?_⟩

  intro e lam S he he1 hbudget hNear

  let χ := a33CentralGraph S ℓ X

  obtain ⟨ha,hηb,hOverlap,haℓ,
    hLower,hUpper,
    hUniqueC,hχC,hReC,hGraphs⟩ :=
    hData S he he1 hbudget hNear

  -- Select the TWO actual endpoint graphs
  -- supplied by the same uniform producer.

  obtain ⟨Dlo,Glo,_,_,hEndLo'⟩ :=
    hGraphs (-1) (Or.inr rfl)

  obtain ⟨Dhi,Ghi,_,_,hEndHi'⟩ :=
    hGraphs 1 (Or.inl rfl)

  have hEndLo : ∀ t ∈ Icc 0 η,
      S.a+m*t ≤ Glo.X t ∧
      Glo.X t ≤ S.a+L*t ∧
      boundaryRePhase
        S.a S.b S.u S.h S.R lam e
        (Glo.X t) (-S.b+t) = 0 := by
    intro t ht
    simpa only [neg_one_mul,sub_neg_eq_add]
      using hEndLo' t ht

  have hEndHi : ∀ t ∈ Icc 0 η,
      S.a+m*t ≤ Ghi.X t ∧
      Ghi.X t ≤ S.a+L*t ∧
      boundaryRePhase
        S.a S.b S.u S.h S.R lam e
        (Ghi.X t) (S.b-t) = 0 := by
    intro t ht
    simpa only [one_mul]
      using hEndHi' t ht

  -- Restrict the actual A33 central receipts
  -- to the OPEN overlap required by A28/A30.

  have hUnique :
      ∀ y ∈ Ioo (-(S.b*(1-θ))) (S.b*(1-θ)),
        ∃! x : ℝ,
          x ∈ Ioo ℓ X ∧
          boundaryRePhase
            S.a S.b S.u S.h S.R lam e
            x y = 0 :=
    fun y hy =>
      hUniqueC y (Ioo_subset_Icc_self hy)

  have hχ :
      ∀ y ∈ Ioo (-(S.b*(1-θ))) (S.b*(1-θ)),
        χ y ∈ Ioo ℓ X ∧
        boundaryRePhase
          S.a S.b S.u S.h S.R lam e
          (χ y) y = 0 :=
    fun y hy =>
      hχC y (Ioo_subset_Icc_self hy)

  -- A28: glue the literal physical pieces.

  obtain ⟨_,_,hAgreeLo,_,_,
    hCollars,hCentralEq,hTipLo,hTipHi,hCut⟩ :=
    a28_shared_selector_receipt
      S.b_pos hθ hθ1
      hηb hOverlap hm hL
      haℓ hLower hUpper
      hEndLo hEndHi hUnique hχ

  -- A29 expects the upper agreement with χ,
  -- not merely with the lower-joined graph.

  have hAgreeHi :
      ∀ t ∈ Ioo (S.b*θ) η,
        Ghi.X t = χ (S.b-t) := by
    intro t ht
    exact
      (a23_upper_overlap
        S.b_pos hθ hθ1 hηb hOverlap
        hm hL hLower hUpper
        hEndHi hUnique hχ).2 t ht |>.2

  -- Both joining points lie strictly inside
  -- the certified A33 central band.

  have hRe :
      ∀ y ∈ Icc
          (-S.b+(S.b*θ+η)/2)
          (S.b-(S.b*θ+η)/2),

        m₀ ≤ (phaseDerivative
          S.a S.b S.u S.h S.R e
          (cartPoint (χ y) y)).re := by

    intro y hy

    apply hReC y

    change S.b * θ < η at hOverlap
    have hyl : -S.b + (S.b * θ + η) / 2 ≤ y := hy.1
    have hyr : y ≤ S.b - (S.b * θ + η) / 2 := hy.2
    constructor
    · change -(S.b * (1 - θ)) ≤ y
      nlinarith only [hyl, hOverlap]
    · change y ≤ S.b * (1 - θ)
      nlinarith only [hyr, hOverlap]

  -- A30: actual derivative of THIS χ.

  have hSlope :=
    a30_central_slope_from_zero_sheet
      (m:=m₀)
      S he he1 hbudget
      hℓ hℓX haℓ
      hθ hθ1 hηb hOverlap
      hm₀ χ hUnique hχ hRe

  let χ₁ (y : ℝ) : ℝ :=
    let D := phaseDerivative
      S.a S.b S.u S.h S.R e
      (cartPoint (χ y) y)
    D.im/D.re

  have hCentral :
      ∀ y ∈ Icc
          (-S.b+(S.b*θ+η)/2)
          (S.b-(S.b*θ+η)/2),
        HasDerivAt χ (χ₁ y) y ∧
        |χ₁ y| ≤ C :=
    fun y hy => (hSlope y hy).2

  -- A29: no independently chosen
  -- global function or Lipschitz constant.

  have hLip :=
    a29_shared_selector_lipschitz
      (θ:=θ) (η:=η) (C:=C)
      Glo Ghi S.b_pos
      hmx.le hmy hV
      hηb hηG
      (mul_nonneg S.b_pos.le hθ.le)
      hOverlap χ χ₁
      hAgreeLo hAgreeHi hCentral

  refine ⟨hηb,hOverlap,
    _,_,_,_,_,_,Glo,Ghi,?_⟩

  intro χ' d f

  -- All these conclusions concern exactly
  -- a28SharedSelector, by definitional equality.

  refine ⟨hEndLo,hEndHi,
    hCollars,hCentralEq,hTipLo,hTipHi,
    hCut,?_⟩

  cases regular with
  | false => exact hLip.2.2.2.2
  | true =>
    have hTs : T ≤ s/2 := by
      unfold T physicalInwardRadius
      exact min_le_left _ _
    have hPair := d66_same_inward_collars S he he1 hbudget
      hr hs hT hTs hηG Dlo Dhi Glo Ghi
    have hEven := d66_glued_cut_even S f χ Glo.X Ghi.X
      hθ1 hOverlap hPair hCollars hCentralEq hUnique hχ hθ
    have hDeriv := d67_shared_selector_derivatives
      Glo Ghi S.b_pos (mul_nonneg S.b_pos.le hθ.le)
      hOverlap hηb hηG χ χ₁ hCollars hCentralEq
      (fun y hy => (hCentral y hy).1)
    exact ⟨hLip.2.2.2.2, hEven, hDeriv.2.2⟩

theorem a42_uniform_glued_signed_cut : A42SignedCutReceipt false :=
  a42_uniform_glued_signed_cut_core false

theorem a42_uniform_glued_signed_cut_regular : A42SignedCutReceipt true :=
  a42_uniform_glued_signed_cut_core true

end
end Nuttall.DeficitII
