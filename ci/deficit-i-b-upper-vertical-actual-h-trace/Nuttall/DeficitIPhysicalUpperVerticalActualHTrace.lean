import Nuttall.DeficitIPhysicalUpperVerticalPDet
import Nuttall.DeficitIPhysicalUpperRotationSideFilters
import Nuttall.DeficitIPhysicalUpperVerticalParametrixTraces
import Nuttall.DeficitIPhysicalUpperVerticalGaugedRowTraces
import Nuttall.DeficitIPhysicalUpperDiskLensExterior
import Nuttall.DeficitIPhysicalUpperExitCommonHTrace

/-! Actual upper vertical H=S P⁻¹ has the same trace from the
two physical rotations. No independent boundary limits are assumed. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set MeasureTheory TruncatedDeformation HomogeneousRow
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.SzegoInfinity Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LocalGDerivative Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix
noncomputable section

private def upperHrow (x y : ℂ) : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.replicateRow (Fin 1) ![x,y]

private theorem upperHrow_tendsto {α : Type*} {L₀ : Filter α}
    {f g : α → ℂ} {x y : ℂ} (hf : Tendsto f L₀ (𝓝 x)) (hg : Tendsto g L₀ (𝓝 y)) :
    Tendsto (fun θ => upperHrow (f θ) (g θ)) L₀ (𝓝 (upperHrow x y)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact hf
  · exact hg

private theorem upperHrow_exit_mul (x y v : ℂ) :
    upperHrow x y*d7ExitShear v=upperHrow x (y+x*v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperHrow,d7ExitShear,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem physical_upper_vertical_actual_H_rotational_common
    {n q : ℕ} (c₀ : Fin n → ℂ) (hq : 0 < q) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam t η δ M L η₀ C G₀ r s dlo dhi K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} {Lchart : ℂ → ℂ} {l₀ : ℂ}
    (Z : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (hu : 0 < u) (hh : 0 < h) (ht : 0 < t)
    (hη : 0 < η) (hδ : 0 < δ) (hHeight : b < b+t-η)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hl₀ : l₀ ∈ closedBall (0:ℂ) s) (hRe : 0 < l₀.re) (hIm : l₀.im < 0)
    (hVert : Z.Z l₀ = cartPoint a (b+t)) (hTube : Z.Z l₀ ∈ U) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    let P := kernelPolynomial c₀
    let ω := scaledMellinWeight q τ d
    let rotate := fun θ : ℝ => l₀*Complex.exp ((θ:ℂ)*I)
    let w := Z.Z
    let ζ := fun l : ℂ => (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun z => weightLog d z
    let f := fun z => Complex.exp (Glog z)
    let Φ := fun z => phaseWithRoot a u h R lam eps z (curvedRoot a b χ z)
    let G := fun z => localG u h R lam eps z (rootSheet a u z (curvedRoot a b χ z))
    let ell := upperVerticalGConstant a u h R lam eps
    let Fplus := fun l => Matrix.diagonal (![Complex.exp (Glog (w l)/2),
      Complex.exp (-(Glog (w l)/2))]:Fin 2 → ℂ)
    let Fminus := fun l => Matrix.diagonal (![Complex.exp (-(Glog (w l)/2)),
      Complex.exp (Glog (w l)/2)]:Fin 2 → ℂ)
    let N := fun l => outerModel (szegoInfinity a b χ (deriv χ) (weightLog d))
      (curvedGamma a b χ (w l)) (szegoFunction a b χ (deriv χ) (weightLog d) (w l))
    let P₀ := fun l => N l*Fplus l*d7B0Inverse (ζ l) (ζ l).arg*
      physicalAiryMatrix (ζ l) .lowerRight*d7RightInverse (ζ l) (ζ l).arg*Fminus l
    let Cexit := fun l => d7ExitCoefficient (f (w l)) (Φ (w l)) (q:ℝ)
    let Y := physicalHomogeneousY c₀ a b χ q τ d
    let S := fun θ : ℝ =>
      Matrix.replicateRow (Fin 1) (physicalYUSRow (physicalUpperDiskLensRegion (rotate θ))
        q ell (G (w (rotate θ))) (f (w (rotate θ))) (Φ (w (rotate θ)))
        (Y (w (rotate θ)) 0) (Y (w (rotate θ)) 1))
    let Pexit := fun θ : ℝ => d7ShiftExit (decide (0<θ)) (P₀ (rotate θ)) (Cexit (rotate θ))
    let H := fun θ : ℝ => S θ*(Pexit θ)⁻¹
    SzegoLocalTubeData a b M L η₀ C G₀ χ (deriv χ) (weightLog d) U V W →
    2/R = 1+eps*(Real.log u+1-(9/4-2*Real.log 2)) →
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) P ω) →
    (∀ θ ∈ Ioo 0 δ, (w (rotate θ)).re < a) →
    (∀ θ ∈ Ioo (-δ) 0, a < (w (rotate θ)).re) →
    ∃ H₀, Tendsto H (𝓝[>] (0:ℝ)) (𝓝 H₀) ∧ Tendsto H (𝓝[<] (0:ℝ)) (𝓝 H₀) := by
  intro X eps d P ω rotate w ζ Glog f Φ G ell Fplus Fminus N P₀ Cexit Y S Pexit H
    D hR hClear hg hWest hEast
  let w₀ := cartPoint a (b+t)
  let g := fun z => (q:ℂ)*(G z-ell/2)
  let U₁ := fun z => Y z 0*Complex.exp (-g z)
  let U₂ := fun z => Y z 1*Complex.exp (g z)
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨hFw,hFe⟩ := physical_upper_rotation_west_east_filters Z hl₀ hVert hδ hWest hEast
  obtain ⟨hU₁,xp,xm,hUplus,hUminus,hDiff⟩ :=
    physical_upper_vertical_gauged_row_traces c₀ hq τ hX hu hh D.graph.height_pos ht
      hη hδ hHeight ha hb₂ D.graph.graph_cont D.graph.left_end D.graph.right_end
      (fun y hy => (D.graph.graph_value y hy).1) hR hClear hg
  have hU₁d : Tendsto U₁ (𝓝 w₀) (𝓝 (U₁ w₀)) := hU₁
  have hU₁w := (hU₁d.mono_left nhdsWithin_le_nhds).comp hFw
  have hU₁e := (hU₁d.mono_left nhdsWithin_le_nhds).comp hFe
  have hU₂w := hUplus.comp hFw
  have hU₂e := hUminus.comp hFe
  have hS : S =ᶠ[𝓝 (0:ℝ)] (fun θ => upperHrow (U₁ (w (rotate θ))) (U₂ (w (rotate θ)))) := by
    have Hnone := physicalUpperDiskLens_row_eventually_exterior hRe q ell Z G f Φ
      (fun z => Y z 0) (fun z => Y z 1)
    filter_upwards [Hnone] with θ hh
    have hv : physicalYUSRow none q ell (G (w (rotate θ))) (f (w (rotate θ)))
        (Φ (w (rotate θ))) (Y (w (rotate θ)) 0) (Y (w (rotate θ)) 1) =
        ![U₁ (w (rotate θ)),U₂ (w (rotate θ))] := by
      funext i
      obtain ⟨h₁,h₂⟩ := physicalYUSRow_entries none q ell (G (w (rotate θ)))
        (f (w (rotate θ))) (Φ (w (rotate θ))) (Y (w (rotate θ)) 0) (Y (w (rotate θ)) 1)
      fin_cases i
      · simpa [U₁,g,physicalSLensCoefficient] using h₁
      · simpa [U₂,g] using h₂
    change Matrix.replicateRow (Fin 1) _ = Matrix.replicateRow (Fin 1) _
    exact congrArg (Matrix.replicateRow (Fin 1)) (hh.trans hv)
  let S₀ := upperHrow (U₁ w₀) xm
  have hExit : xp=xm+U₁ w₀*Cexit l₀ := by
    change xp=xm+U₁ w₀*d7ExitCoefficient (f (w l₀)) (Φ (w l₀)) (q:ℝ)
    rw [show w l₀=w₀ from hVert]
    rw [show U₁ w₀ = P.eval w₀*Complex.exp (-g w₀) by
      change physicalHomogeneousY c₀ a b χ q τ d w₀ 0*Complex.exp (-g w₀) = _
      rw [physicalHomogeneousY_first]]
    have hqC : ((q:ℝ):ℂ) = (q:ℂ) := by norm_cast
    change xp=xm+(P.eval w₀*Complex.exp (-g w₀))*
      (Complex.exp (weightLog d w₀)*
        Complex.exp (((q:ℝ):ℂ)*phaseWithRoot a u h R lam eps w₀ (curvedRoot a b χ w₀)))
    rw [hqC]
    change xp=xm+(P.eval w₀*Complex.exp (-g w₀))*
      (Complex.exp (weightLog d w₀)*
        Complex.exp ((q:ℂ)*phaseWithRoot a u h R lam eps w₀ (curvedRoot a b χ w₀))) at hDiff
    exact hDiff
  have hSw : Tendsto S (𝓝[>] (0:ℝ)) (𝓝 (S₀*d7ExitShear (Cexit l₀))) := by
    rw [show S₀*d7ExitShear (Cexit l₀)=upperHrow (U₁ w₀) xp from
      (upperHrow_exit_mul _ _ _).trans (congrArg (upperHrow (U₁ w₀)) hExit.symm)]
    exact (upperHrow_tendsto hU₁w hU₂w).congr' (hS.filter_mono nhdsWithin_le_nhds).symm
  have hSe : Tendsto S (𝓝[<] (0:ℝ)) (𝓝 S₀) :=
    (upperHrow_tendsto hU₁e hU₂e).congr' (hS.filter_mono nhdsWithin_le_nhds).symm
  obtain ⟨hPw,hPe⟩ := physical_upper_vertical_P_rotational_traces D Z hu ht hqR
    hl₀ hRe hIm hVert hTube
  have hPw' : Tendsto Pexit (𝓝[>] (0:ℝ)) (𝓝 (P₀ l₀*d7ExitShear (Cexit l₀))) := by
    apply hPw.congr'
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    change 0 < θ at hθ
    simp [Pexit,rotate,P₀,Cexit,w,ζ,Glog,f,Φ,Fplus,Fminus,N,hθ]
  have hPe' : Tendsto Pexit (𝓝[<] (0:ℝ)) (𝓝 (P₀ l₀)) := by
    apply hPe.congr'
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    change θ < 0 at hθ
    simp [Pexit,rotate,P₀,Cexit,w,ζ,Glog,f,Φ,Fplus,Fminus,N,not_lt_of_gt hθ]
  have hζ : ζ l₀ ≠ 0 := by
    apply mul_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hqR _).ne'
    · intro H
      rw [H,Complex.zero_re] at hRe
      exact (lt_irrefl _ hRe)
  have hDet : (P₀ l₀).det ≠ 0 :=
    physical_upper_vertical_unshifted_P_det_ne_zero hζ
  exact ⟨S₀*(P₀ l₀)⁻¹,physical_upper_exit_common_H_trace hDet hSw hSe hPw' hPe'⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_vertical_actual_H_rotational_common
