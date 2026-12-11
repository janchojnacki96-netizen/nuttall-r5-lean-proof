import Nuttall.DeficitIComplexMellinLabels
import Nuttall.DeficitIMellinScalarSaddle
import Nuttall.DeficitIPhaseParameters

/-!
Exact scalar data for the existing B42 window, at the actual
determinant labels X=thetaScale t and λ=p/q. This does not construct
the contour, identify its factorized exponential weight, or claim
a≥0 before the existing Mellin clearance is applied.
-/
namespace Nuttall.DeficitI

open Filter
open scoped Topology
open Nuttall.DeficitI.MellinScalarSaddle

noncomputable section

set_option autoImplicit false

/-- Preserve the existing B42 cutoff n, and instantiate its five scalar
input identities on the same (q,p,t). The normalization is the
existing positive Lambert branch; no independent d is chosen. Use
C=9/4−2 log 2 for the manuscript's full physical weight. -/
theorem eventually_complex1400_mellin_scalar_inputs {C k : ℝ}
    (hk : 0<k) (hk₁ : k<1) (n : ℕ) :
    ∀ᶠ q : ℕ in atTop,
      n≤q ∧
      ∀ p : ℕ, q<p → p≤q+⌊k*(q:ℝ)/Real.log q⌋₊ →
        ∀ t : ℝ, 0≤t → thetaScale t≤(1400:ℝ)*(q:ℝ) →
          let X := thetaScale t
          let lam := (p:ℝ)/(q:ℝ)
          ∃ (hq : 0<q) (hX : 0<X),
            let ε := (mellinW q X hq hX)⁻¹
            let d := 4*(q:ℝ)*ε
            Real.pi≤X ∧ X≤(1400:ℝ)*(q:ℝ) ∧
            (1/2:ℝ)≤lam ∧ lam≤1+k/Real.log (q:ℝ) ∧ (q:ℝ)*lam=(p:ℝ) ∧
            0<ε ∧ 0<d ∧
            ∃ a b u h R : ℝ, 0<R ∧ 0<u ∧ 0≤b ∧
              h=lam*R/(2+ε*R) ∧ u=R-h ∧ a=u-h ∧ b^2=4*u*h ∧
              2/R=1+ε*(Real.log u+1-C) := by
  filter_upwards [eventually_complex1400_mellin_labels hk hk₁ n] with q hLabels
  obtain ⟨hqCut,hAt⟩ := hLabels
  refine ⟨hqCut,?_⟩
  intro p hqp hpr t ht hXU
  obtain ⟨hq,_,hX,_,hπ,hXA,hLamLo,hLam,hLamBox,hDegree⟩ := hAt p hqp hpr t ht hXU
  let lam := (p:ℝ)/(q:ℝ)
  let ε := (mellinW q (thetaScale t) hq hX)⁻¹
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<4*(q:ℝ)*ε := mul_pos (mul_pos (by norm_num) hqR) hε
  have hLamPos : 0<lam := (show (0:ℝ)<1/2 by norm_num).trans_le hLamLo
  obtain ⟨R,hR,_,hu,hb,hS,hU,hA,hB,hSolve⟩ :=
    exists_scalar_saddle (C:=C) (lam:=lam) (ε:=ε) hLamPos hLamBox hε.le
  exact ⟨hq,hX,hπ,hXA,hLamLo,hLam,hDegree,hε,hd,
    scalarA lam ε R,scalarB lam ε R,scalarU lam ε R,scalarH lam ε R,R,
    hR,hu,hb.le,hS,hU,hA,hB,hSolve⟩

end

#print axioms Nuttall.DeficitI.eventually_complex1400_mellin_scalar_inputs

end Nuttall.DeficitI
