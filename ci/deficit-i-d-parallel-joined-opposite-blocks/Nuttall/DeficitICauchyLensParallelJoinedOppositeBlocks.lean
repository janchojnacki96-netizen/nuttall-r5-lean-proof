import Nuttall.DeficitICauchyLensParallelJoinedOpposite
import Nuttall.DeficitICauchyJoinedGraphArclength

/-! The two physical Cauchy entries between a parallel lens piece and
the opposite guarded joined graph. Both coordinates are true arclength
on the very same physical anchored pieces. -/

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend

noncomputable section

/-- The exact two stops and common anchor can be supplied by C44. The
opposite joined graph starts at that very height and runs inward.
The regular-domain and anchored slope certificates are still explicit;
this result is not an assertion that the whole physical contour is
already assembled. The source signs are independent. -/
theorem PhysicalEndpointInverseCertificate.parallel_joinedOpposite_crossOperators
    {A : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {χ x : ℝ → ℝ}
    {R S dlo dhi K ρ e f M l u a w loG eG hiG BG KG : ℝ} {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (q : Scales) (tipUpper bank : Bool)
    (C : Chart q A Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tipUpper))
    (hS : q.S = S) (hρ : 0 < ρ) (hC₁ : 0 < q.C₁)
    (hsmall : 2*q.c₁ ≤ q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (he₀ : 2*(q.C₁*ρ) ≤ e) (he : e < S) (hf : f ∈ Icc (2*(q.C₁*ρ)) S)
    (hM : 0 ≤ M) (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let j := endpointLensUpper tipUpper bank
    let m := q.c₁*ρ
    let p₀ := D.Z (lensHorizontal m j e)
    let g := joinedPhysical l u a w ρ (!bank) χ x
    let η := -sideSign tipUpper
    CauchyRegularCurveData (d8GuardedGraphPoint g η p₀.im)
      (d8GuardedGraphVelocity g η p₀.im) (d8GuardedGraphAcceleration g η p₀.im)
      loG 0 eG hiG 1 KG (BG+1) →
    graphPoint g p₀.im = D.Z (lensHorizontal m (!j) f) →
    (∀ t ∈ Icc 0 eG, |g (p₀.im+η*t) - g p₀.im| ≤ M*|(p₀.im+η*t)-p₀.im|) →
    let d := q.C₁*ρ
    let wP := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    let LP := cauchyCurveArclength wP (2*d) e
    let P := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r))
      wP (2*d) (d/2) S
    let vP := cauchyCurveArclengthTangent wP (2*d) (d/2) S
    let wG := d8GuardedGraphVelocity g η p₀.im
    let LG := cauchyCurveArclength wG 0 eG
    let G := cauchyCurveArclengthParam (d8GuardedGraphPoint g η p₀.im) wG 0 loG hiG
    let vG := cauchyCurveArclengthTangent wG 0 loG hiG
    let δ := ((2*m)/((10/9 : ℝ)*dhi))/(1+d8LensTurnSpeedCap dlo/q.my+M)
    let N := √(LP*LG)/(2*Real.pi*δ)
    ∃ T U : CauchyArcOp, ‖T‖ ≤ N ∧ ‖U‖ ≤ N ∧
      CauchyEndpointBlockRep (Icc 0 LP) (Icc 0 LG) P G vG σ T ∧
      CauchyEndpointBlockRep (Icc 0 LG) (Icc 0 LP) G P vP τ U := by
  intro j m p₀ g η HG hjoin hLip d wP LP P vP wG LG G vG δ N
  have hη : η = 1 ∨ η = -1 := by
    rcases C.sign with h | h
    · exact Or.inr (by simp only [η,h])
    · exact Or.inl (by simp only [η,h,neg_neg])
  have hη₂ : η*η = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
  have HP := D.regular_lensParallel j hρ q.c₁_pos hC₁ hsmall hdlo hdhi he₀ he
  have hPfin : CauchyFiniteArcData P vP LP := HP.arclengthParam.toFiniteArcData
  have hGfin : CauchyFiniteArcData G vG LG :=
    (d8GuardedGraph_finiteArclength hη HG).1.toFiniteArcData
  have hδ : 0 < δ := by
    dsimp only [δ,m,d8LensTurnSpeedCap]
    positivity [q.c₁_pos,q.my_pos]
  have hsep (s : ℝ) (hs : s ∈ Icc 0 LP) (t : ℝ) (ht : t ∈ Icc 0 LG) :
      δ ≤ ‖G t - P s‖ := by
    let i := cauchyCurveArclengthInv wP (2*d) (d/2) S s
    let k := cauchyCurveArclengthInv wG 0 loG hiG t
    let y := p₀.im+η*k
    have hi : i ∈ Icc (2*(q.C₁*ρ)) e := HP.inverse_mem hs
    have hk : k ∈ Icc 0 eG := HG.inverse_mem ht
    have hy : 0 ≤ (-sideSign tipUpper)*(y-p₀.im) := by
      change 0 ≤ η*((p₀.im+η*k)-p₀.im)
      have H : η*((p₀.im+η*k)-p₀.im) = k := by
        calc
          _ = (η*η)*k := by ring
          _ = _ := by rw [hη₂,one_mul]
      rw [H]
      exact hk.1
    change δ ≤ ‖graphPoint g y - D.Z (lensTransition ρ q.c₁ q.C₁ j i)‖
    exact D.parallel_joinedOpposite_distance (χ := χ) (x := x) (l := l) (u := u)
      (a := a) (w := w) (y := y) q tipUpper bank C hS hρ hC₁ hsmall hdlo hdhi hi he hf hM
      hjoin hy (hLip k hk)
  have hsep' (t : ℝ) (ht : t ∈ Icc 0 LG) (s : ℝ) (hs : s ∈ Icc 0 LP) :
      δ ≤ ‖P s - G t‖ := by rw [norm_sub_rev]; exact hsep s hs t ht
  obtain ⟨T,hT,hTr⟩ := cauchySeparated_finite_arcs hσ hPfin hGfin hδ hsep
  obtain ⟨U,hU,hUr⟩ := cauchySeparated_finite_arcs hτ hGfin hPfin hδ hsep'
  refine ⟨T,U,hT,?_,hTr,hUr⟩
  exact hU.trans_eq (by dsimp only [N]; rw [mul_comm LG LP])

end
end Nuttall.DeficitI
