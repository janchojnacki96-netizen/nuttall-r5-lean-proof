import Nuttall.DeficitIIExteriorPartition
import Nuttall.DeficitIIUpperRingMass
import Nuttall.DeficitIICentralMassReceipt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

/-- A local, genuine integrability and
absolute-mass receipt. -/
def c44Receipt
    (ν : ℝ → ℂ) (U : Set ℝ)
    (A : ℝ) : Prop :=
  IntegrableOn ν U volume ∧
  c8AbsMass volume ν U ≤ A

/-- Restrict a local receipt to a smaller set.

No global integrability is assumed. -/
theorem c44_receipt_restrict
    {ν : ℝ → ℂ}
    {U V : Set ℝ}
    {A : ℝ}
    (hU : c44Receipt ν U A)
    (hsub : V ⊆ U) :

    c44Receipt ν V A := by

  unfold c44Receipt at hU ⊢

  refine ⟨hU.1.mono_set hsub,?_⟩

  have hI :
      Integrable (fun y : ℝ => ‖ν y‖)
        (volume.restrict U) :=
    hU.1.norm

  calc
    c8AbsMass volume ν V ≤
        c8AbsMass volume ν U := by

      unfold c8AbsMass

      exact integral_mono_measure
        (Measure.restrict_mono hsub le_rfl)
        (Eventually.of_forall
          (fun y => norm_nonneg (ν y)))
        hI

    _ ≤ A := hU.2

/-- Union bound for absolute mass.

Overlapping endpoints are permitted.
In fact no disjointness is needed at all. -/
theorem c44_receipt_union
    {ν : ℝ → ℂ}
    {U V : Set ℝ}
    {A B : ℝ}

    (hU : c44Receipt ν U A)
    (hV : c44Receipt ν V B) :

    c44Receipt ν (U ∪ V) (A+B) := by

  unfold c44Receipt at hU hV ⊢

  refine ⟨hU.1.union hV.1,?_⟩

  have hIU :
      Integrable (fun y : ℝ => ‖ν y‖)
        (volume.restrict U) :=
    hU.1.norm

  have hIV :
      Integrable (fun y : ℝ => ‖ν y‖)
        (volume.restrict V) :=
    hV.1.norm

  calc
    c8AbsMass volume ν (U ∪ V) ≤

        ∫ y, ‖ν y‖
          ∂(volume.restrict U +
            volume.restrict V) := by

      unfold c8AbsMass

      exact integral_mono_measure
        (Measure.restrict_union_le U V)
        (Eventually.of_forall
          (fun y => norm_nonneg (ν y)))
        (hIU.add_measure hIV)

    _ =
        c8AbsMass volume ν U +
          c8AbsMass volume ν V := by

      unfold c8AbsMass

      exact integral_add_measure hIU hIV

    _ ≤ A+B :=
      add_le_add hU.2 hV.2

/-- Assemble the exact literal remainder.

Bm, Br, Bi, Bf are RAW absolute budgets.
Bn is the NORMALIZED upper near-ring budget.

The same saddle normalization is used
throughout. No global tail is assumed. -/
theorem c44_assemble_exterior_mass
    {a b u h R lam e xstar : ℝ}
    (q p : ℕ)
    (χ : ℝ → ℝ)
    (V B r₀ ystar : ℝ)
    (Bm Br Bn Bi Bf : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (hu : 0 < u)
    (hb : 0 < b)
    (hx : 0 < xstar)

    (hlo : χ (-b)+e^6 ≤ xstar)
    (hhi : χ b+e^6 ≤ xstar)
    (hp : (q:ℝ)*lam = (p:ℝ)) :

    let φ :=
      c18LiteralPhi
        a b u h R lam e χ

    let ν :=
      c14GlobalDensity q e b xstar χ
        (c18LiteralG a b u h R lam e χ)
        (calibratedMellinLevel a u h R lam e)

    let E := c43Remainder q ystar

    let U :=
      c19RemoteBand q e b V B r₀ ystar

    let T :=
      c39UpperNearBand q e b V B r₀ ystar

    let Lr :=
      c43LowerRemoteBand q e b V B r₀ ystar

    let Ln :=
      c42LowerNearBand q e b V B r₀ ystar

    let Nstar :=
      Real.exp ((q:ℝ)*
        (c13Action e φ
          (cartPoint xstar ystar)).re)

    -- C32a: raw middle mass.
    c44Receipt ν (Icc (-b) b) Bm →

    -- C19c: raw upper remote mass.
    c44Receipt ν U Br →

    -- C41b: normalized upper near-ring mass.
    (IntegrableOn ν T volume ∧
      c8AbsMass volume ν T / Nstar ≤ Bn) →

    -- C38: both intermediate wings.
    c44Receipt ν
      (c38IntermediateSet b e V) Bi →

    -- C37: both far wings.
    c44Receipt ν (c37FarSet b) Bf →

    IntegrableOn ν E volume ∧

    c8AbsMass volume ν E ≤
      Bm+2*Br+2*Nstar*Bn+Bi+Bf ∧

    c8AbsMass volume ν E / Nstar ≤
      (Bm+2*Br+Bi+Bf)/Nstar+2*Bn := by

  intro φ ν E U T Lr Ln Nstar
    hMid hRemote hNear hInt hFar

  have hN : 0 < Nstar :=
    Real.exp_pos _

  -- Restore the raw mass of the upper
  -- near ring before summing it.
  have hNearRaw :
      c44Receipt ν T (Nstar*Bn) := by

    refine ⟨hNear.1,?_⟩

    have H :=
      (div_le_iff₀ hN).mp hNear.2

    exact H.trans_eq (mul_comm Bn Nstar)

  -- C43: reflection of the actual C19 band.
  obtain ⟨hIR,hEqR⟩ :=
    c43_literal_remote_reflection
      q p χ V B r₀ ystar
      hq he hu hb hx
      hlo hhi hp hRemote.1

  have hLowerRemote :
      c44Receipt ν Lr Br :=
    ⟨hIR,hEqR.trans_le hRemote.2⟩

  -- C42: reflection of the actual near ring.
  obtain ⟨hIN,hEqN⟩ :=
    c42_lower_ring_mass_reflection
      q p χ V B r₀ ystar
      hq he hu hb hx
      hlo hhi hp hNear.1

  have hLowerNear :
      c44Receipt ν Ln (Nstar*Bn) :=
    ⟨hIN,hEqN.trans_le hNearRaw.2⟩

  -- Use the clipped exact partition.
  -- No extra saddle-window room is required.
  have hMidE :
      c44Receipt ν
        (Icc (-b) b ∩ E) Bm :=
    c44_receipt_restrict
      hMid inter_subset_left

  have hIntE :
      c44Receipt ν
        (c38IntermediateSet b e V ∩ E) Bi :=
    c44_receipt_restrict
      hInt inter_subset_left

  have hFarE :
      c44Receipt ν
        (c37FarSet b ∩ E) Bf :=
    c44_receipt_restrict
      hFar inter_subset_left

  have hUpper :=
    c44_receipt_union
      hRemote hNearRaw

  have hLower :=
    c44_receipt_union
      hLowerRemote hLowerNear

  have hTransition :=
    c44_receipt_union hUpper hLower

  have hWings :=
    c44_receipt_union hIntE hFarE

  have hAll :=
    c44_receipt_union hMidE
      (c44_receipt_union
        hTransition hWings)

  have hPartition :
      E =
        (Icc (-b) b ∩ E) ∪
          (((U ∪ T) ∪ (Lr ∪ Ln)) ∪
            ((c38IntermediateSet b e V ∩ E) ∪
              (c37FarSet b ∩ E))) :=
    c43_exact_partition
      q e b V B r₀ ystar hb.le

  rw [← hPartition] at hAll

  have hRaw :
      c8AbsMass volume ν E ≤
        Bm+2*Br+2*Nstar*Bn+Bi+Bf := by

    exact hAll.2.trans_eq (by ring)

  refine ⟨hAll.1,hRaw,?_⟩

  -- Divide ONCE by the original Nstar.
  apply (div_le_iff₀ hN).mpr

  calc
    _ ≤ Bm+2*Br+2*Nstar*Bn+Bi+Bf :=
      hRaw

    _ =
        ((Bm+2*Br+Bi+Bf)/Nstar+2*Bn)*
          Nstar := by

      field_simp [hN.ne'] <;> ring

/-- Add the two actual C12 windows to the
exact remainder.

Global integrability is a conclusion.
The total mass uses the original density. -/
theorem c44_total_from_windows
    (ν : ℝ → ℂ)
    (q : ℕ) (ystar : ℝ)
    (Bplus Bminus Btail : ℝ)

    (hPlus :
      c44Receipt ν
        (c14Window q ystar) Bplus)

    (hMinus :
      c44Receipt ν
        (c14Window q (-ystar)) Bminus)

    (hTail :
      c44Receipt ν
        (c43Remainder q ystar) Btail) :

    Integrable ν volume ∧

    (∫ y : ℝ, ‖ν y‖) ≤
      Bplus+Bminus+Btail := by

  have H :=
    c44_receipt_union
      (c44_receipt_union hPlus hMinus)
      hTail

  have hCover :
      (c14Window q ystar ∪
        c14Window q (-ystar)) ∪
        c43Remainder q ystar =
          univ := by

    unfold c43Remainder
    exact union_compl_self _

  rw [hCover] at H

  simpa [c44Receipt,c8AbsMass] using H

end
end Nuttall.DeficitII





