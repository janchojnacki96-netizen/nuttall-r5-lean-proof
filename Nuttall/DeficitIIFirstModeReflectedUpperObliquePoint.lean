import Nuttall.DeficitIIFirstModeReflectedObliqueGerm

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Matrix BigOperators ComplexConjugate

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Last reflected oblique: exact same-point
    cancellation of the two sector continuations.

    Only P and the scalar jump are reflected.
    The lower row keeps its original c and ell.

    No literal value on the seam is prescribed. -/
theorem firstMode_reflected_upperOblique_samePoint
    (q p : ℕ)
    (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell w ζ : ℂ)
    {Xr L η B K : ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hd : 0 < d) (hu : 0 < u)
    (hEven : ∀ y ∈ Icc (-b) b, χ (-y)=χ y)
    (hCut : conj w ∉ curvedCut b χ)
    (hIm : w.im ≠ 0)
    (hDU : conj w ∈ firstModeLogDomain d)
    (hDL : w ∈ firstModeLogDomain d)
    (hζ : ζ ≠ 0)
    (hPhase :
      -(4/3:ℂ)*d7PolarPower ‖ζ‖ ζ.arg (3/2) =
        (q:ℂ)*phaseWithRoot a u h R lam ε (conj w)
          (curvedRoot a b χ (conj w))) :
    let P := fun s : Sector =>
      d7Reflection false
        (d7PhysicalParametrix
          (firstModeOuterUnit a b d χ (conj w))
          (firstModeHalfWeightUnit d (conj w))
          s ζ ζ.arg)
    let S := fun region =>
      firstModeLensRow region
        q p a b u h R lam d ε χ c ell w
    (S none ᵥ* (P .upperRight)⁻¹) =
      (S (some true) ᵥ* (P .upperLeft)⁻¹) := by

  intro P S

  let fU := firstModePrefactor d (conj w)
  let fL := firstModePrefactor d w

  let φU := phaseWithRoot a u h R lam ε (conj w)
    (curvedRoot a b χ (conj w))

  let φL := phaseWithRoot a u h R lam ε w
    (curvedRoot a b χ w)

  let t := Complex.exp (firstModeLog d (conj w)/2)

  let N := firstModeOuterUnit a b d χ (conj w)
  let F := firstModeHalfWeightUnit d (conj w)

  let PU := fun s : Sector =>
    d7PhysicalParametrix N F s ζ ζ.arg

  let E := (N:Mat)*d7Weight t*d7B0Inverse ζ ζ.arg
  let T := d7Tail ζ ζ.arg t
  let Ti := d7TailInverse ζ ζ.arg t

  let kU := (fU*Complex.exp ((q:ℂ)*φU))⁻¹
  let kL := (fL*Complex.exp ((q:ℂ)*φL))⁻¹

  have ht : t ≠ 0 := Complex.exp_ne_zero _
  have hf : t^2=fU := firstModeHalfWeight_sq hDU

  -- Literal signed prefactor reflection.

  have hfReflect : fL=conj fU := by
    have H := firstModeLog_conj_of_domain hd hDU
    rw [Complex.conj_conj] at H
    change firstModePrefactor d w =
      conj (firstModePrefactor d (conj w))
    rw [←exp_firstModeLog hDL,
      ←exp_firstModeLog hDU,H,Complex.exp_conj]

  -- Actual phase reflection, with NO minus sign.

  have hImU : (conj w).im ≠ 0 := by
    simpa only [Complex.conj_im,neg_ne_zero]
      using hIm

  have hφReflect : φL=conj φU := by
    have H := physical_G_and_phase_off_cut_height_reflection
      (h:=h) (R:=R) (lam:=lam) (eps:=ε)
      hu HS.graph.height_pos HS.graph.graph_cont
      ⟨HS.graph.left_end,HS.graph.right_end⟩
      (fun y hy => (HS.graph.graph_value y hy).1)
      hEven hCut hImU
    simpa only [φL,φU,Complex.conj_conj]
      using H.2

  have hk : conj kU=kL := by
    dsimp only [kU,kL]
    rw [hfReflect,hφReflect]
    simp [map_mul,←Complex.exp_conj]

  -- Upper oblique jump before reflection.

  have hTail :
      Ti*Ray.upperOblique.jump*T =
        d7WeightedRayJump Ray.upperOblique kU :=
    physicalOblique_d7_tail_jump
      true ζ ζ.arg t fU φU q ht hf hPhase

  have hTT : T*Ti=1 :=
    (d7Tail_inverse_pair ζ ζ.arg t ht).1

  have hP (s : Sector) :
      PU s=E*physicalAiryMatrix ζ s*T := by
    change
      ((N:Mat)*d7Weight t*d7B0Inverse ζ ζ.arg*
        physicalAiryMatrix ζ s*
        d7RightInverse ζ ζ.arg*d7WeightInverse t) = _
    simp only [E,T,d7Tail,mul_assoc]

  have hPJ : PU .upperRight =
      PU .upperLeft *
        d7WeightedRayJump Ray.upperOblique kU := by

    rw [hP .upperRight,hP .upperLeft,←hTail]

    change E*physicalAiryMatrix ζ
        Ray.upperOblique.plusSide*T =
      E*physicalAiryMatrix ζ
        Ray.upperOblique.minusSide*T*
          (Ti*Ray.upperOblique.jump*T)

    rw [physicalAiryMatrix_jump ζ Ray.upperOblique]

    calc
      _ = E*physicalAiryMatrix ζ
          Ray.upperOblique.minusSide*
            (T*Ti)*Ray.upperOblique.jump*T := by
              rw [hTT,mul_one]
              simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

  -- Reflect the matrix jump with restored labels.

  let J := JumpAlgebra.lower kL

  have hPLJ :
      P .upperRight=P .upperLeft*J := by
    have H := d7_lower_jump_same_labels
      (PU .upperLeft) (PU .upperRight)
      Ray.upperOblique kU hPJ
    rw [hk] at H
    exact H

  -- The ORIGINAL lower numerator:
  -- some true has coefficient -kL.
  -- Multiplication by J restores region none.

  let X (region : Option Bool) : Mat :=
    fun _ j => S region j

  have hK :
      kL=fL⁻¹*Complex.exp (-((q:ℂ)*φL)) := by
    dsimp only [kL]
    rw [mul_inv_rev,Complex.exp_neg,mul_comm]

  have hX : X none=X (some true)*J := by
    have hJ : J=JumpAlgebra.lower
        (fL⁻¹*Complex.exp (-((q:ℂ)*φL))) :=
      congrArg JumpAlgebra.lower hK
    rw [hJ]
    apply Matrix.ext
    intro i j
    fin_cases j <;>
      simp [X,S,fL,φL,firstModeLensRow,
        physicalSLensCoefficient,JumpAlgebra.lower,
        Matrix.mul_apply,Fin.sum_univ_two] <;> ring

  -- Genuine units, not an assumed determinant.

  obtain ⟨Um,hm⟩ :=
    b19_parametrix_isUnit N F .upperLeft hζ

  obtain ⟨Up,hp⟩ :=
    b19_parametrix_isUnit N F .upperRight hζ

  let Bm := d7ReflectionUnit false Um
  let Bp := d7ReflectionUnit false Up

  have hBm : (Bm:Mat)=P .upperLeft := by
    change d7Reflection false (Um:Mat)=_
    rw [hm]

  have hBp : (Bp:Mat)=P .upperRight := by
    change d7Reflection false (Up:Mat)=_
    rw [hp]

  have hBJ : (Bp:Mat)=(Bm:Mat)*J := by
    rw [hBm,hBp]
    exact hPLJ

  have H := d7_common_right_jump_cancel
    (X (some true)) (X none) Bm Bp J hX hBJ

  have hMat :
      X none*(P .upperRight)⁻¹ =
        X (some true)*(P .upperLeft)⁻¹ := by
    simpa only [Matrix.coe_units_inv,hBm,hBp]
      using H

  funext j

  have hEntry := congrArg (fun M : Mat => M 0 j) hMat

  change (X none*(P .upperRight)⁻¹) 0 j =
    (X (some true)*(P .upperLeft)⁻¹) 0 j at hEntry

  simpa only [X,Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum] using hEntry

end
end Nuttall.DeficitII
