import Nuttall.DeficitIILiteralZeroPair
import Nuttall.DeficitIICentralZeroMotion

namespace Nuttall.DeficitII
open Complex Set
noncomputable section

/-- Motion of the original D36 literal zeros.

Both zeros retain their complex action,
prefactor and physical reference receipt.
The derivative bounds are exactly D51's output. -/
theorem d53_motion_of_literal_pair
    (B E q e₀ l K N lam₁ lam₂ : ℝ)
    (X : TempoParam → TempoJointSpace)
    (A P : TempoParam → ℂ)

    (hB : 0 < B)
    (hq : 0 < q)
    (he₀ : 0 < e₀)
    (hK : 0 ≤ K)
    (hN : 0 ≤ N)
    (hhalf : e₀/2 ≤ l)
    (hlam : lam₁ < lam₂)

    (hPair :
      D52LiteralZero B E q e₀ l lam₁ X A P ∧
      D52LiteralZero B E q e₀ l lam₂ X A P) :

    let H (e lam : ℝ) :=
      tempoLogAmplitude q e
        (A (e,lam))
        (Complex.log (P (e,lam)))

    let DE (e lam : ℝ) :=
      deriv (fun t => H t lam) e

    let DL (e lam : ℝ) :=
      deriv (fun t => H e t) lam

    let δ :=
      (2*K*q*e₀^2+
        2*(N+2)/e₀+N+
        2*B*q*(e₀-l))/(B*q*e₀/2)

    (∀ e ∈ Icc l e₀,
      ∀ lam ∈ Icc lam₁ lam₂,

        (HasDerivAt (fun t => H t lam)
          (DE e lam) e ∧

         |DE e lam+2*B*q*e| ≤
          K*q*e^2+(N+2)/e ∧

         DE e lam ≤ -B*q*e) ∧

        (HasDerivAt (fun t => H e t)
          (DL e lam) lam ∧

         |DL e lam-2*B*q*e| ≤
          K*q*e^2+N ∧

         B*q*e ≤ DL e lam)) →

    ∃ e₁ ∈ Ioo l e₀,
    ∃ e₂ ∈ Ioo l e₀,

      D52LiteralZeroAt
        B E q e₀ lam₁ e₁ X A P ∧

      D52LiteralZeroAt
        B E q e₀ lam₂ e₂ X A P ∧

      e₁ < e₂ ∧

      0 ≤ δ ∧

      |(e₂-e₁)-(lam₂-lam₁)| ≤
        δ*(lam₂-lam₁) := by

  intro H DE DL δ hSlopes

  -- Extract the actual zeros, without
  -- replacing their literal witnesses.
  obtain ⟨e₁,he₁,hLiteral₁⟩ := hPair.1
  obtain ⟨e₂,he₂,hLiteral₂⟩ := hPair.2

  have hZero (lam ec : ℝ)
      (h : D52LiteralZeroAt
        B E q e₀ lam ec X A P) :

      H ec lam = 0 := by

    obtain ⟨A₀,P₀,_,_,_,hzero,_⟩ := h

    exact hzero

  have hzero₁ :=
    hZero lam₁ e₁ hLiteral₁

  have hzero₂ :=
    hZero lam₂ e₂ hLiteral₂

  -- Direct application of the existing D48.
  -- No repeated mean-value argument.
  have hMotion :=
    d48_zero_motion H DE DL
      (K:=K) (N:=N)
      hB hq he₀ hK hN hhalf
      (Ioo_subset_Icc_self he₁)
      (Ioo_subset_Icc_self he₂)
      hlam hzero₁ hzero₂

      (fun e he lam hl =>
        (hSlopes e he lam hl).1)

      (fun e he lam hl =>
        (hSlopes e he lam hl).2)

  have hgap : 0 ≤ e₀-l :=
    sub_nonneg.mpr
      (he₁.1.le.trans he₁.2.le)

  have hδ : 0 ≤ δ := by
    dsimp [δ]
    positivity

  exact ⟨e₁,he₁,e₂,he₂,
    hLiteral₁,hLiteral₂,
    hMotion.1,hδ,hMotion.2⟩

end
end Nuttall.DeficitII
