import Nuttall.DeficitIMellinActualExteriorVerticalDelta

/-! Transfer the already proved B44b tail estimate to the literal
normalized D1 row. The radius, scale, Szegő data and absorption
thresholds are unchanged. No new tail estimate is assumed. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.PhysicalVerticalJumpBound Nuttall.DeficitI.PhysicalVerticalOuterBound
open Nuttall.DeficitI.OuterPhysicalPrefactor
open scoped ENNReal Matrix Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

/-- Existing B44b L∞/L² on both physical rays applies to the
*actual* row jump minus identity, with exactly its absorption
guards. This is a same-witness result for a fixed exterior disk
radius; it does not claim a bound on the disk's circular arcs. -/
theorem actual_calibrated_exterior_jump_sub_one_Linfty_L2
    {q p : ℕ} {a b u h R lam ε σ d ρ u₀ U₀ b₀ B₀ Xr L η B G : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (DP : PhaseData a b u h R lam ε)
    (hp : (q:ℝ)*lam=(p:ℝ)) (hsolve : 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)))
    (hσ : σ=1 ∨ σ= -1) (hL : 0≤L)
    (hu₀ : 0<u₀) (hu : u₀≤u) (hb₀ : 0<b₀) (hb : b₀≤b) (hB : b≤B₀)
    (hU : u+h+a≤U₀) (hρ : 0<ρ) (hρ₁ : ρ≤1) (hd : 0<d) (hda : 128≤d*a)
    (hk : 4≤exteriorRayDecayCoeff u₀ U₀ b₀ B₀*((q:ℝ)*ε))
    (hlarge : 8*szegoInfinityExponentCap G L*Real.sqrt (1+2*B₀) ≤
      exteriorRayDecayCoeff u₀ U₀ b₀ B₀*((q:ℝ)*ε)*ρ^2) :
    let k := exteriorRayDecayCoeff u₀ U₀ b₀ B₀*((q:ℝ)*ε)
    let I₀ := szegoInfinityExponentCap G L
    let A := (verticalOuterUniformConstant I₀ B₀ a b/Real.sqrt ρ)*Real.exp (-k*ρ^(3/2:ℝ)/4)
    let j (s : ℝ) :=
      physicalMellinExteriorRayJump q a b u h R lam d ε χ
        (calibratedMellinLevel a u h R lam ε) (physicalMellinTailPoint a b σ 0 s)-1
    (∀ s ∈ Ioi ρ, ‖j s‖ ≤ A*Real.exp (-s)) ∧
    MemLp j ∞ (volume.restrict (Ioi ρ)) ∧
    (∀ s ∈ Ioi ρ, ‖j s‖ ≤ A) ∧
    MemLp j 2 (volume.restrict (Ioi ρ)) ∧
    (∫ s in Ioi ρ, ‖j s‖^2) ≤ A^2/2 := by
  intro k I₀ A j
  let Δ := physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
    (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h R lam ε σ d (q:ℝ)
  have hq : 0≤(q:ℝ) := Nat.cast_nonneg q
  obtain ⟨hPoint,hInf,hMax,hTwo,hSq⟩ :=
    actualPhysicalVerticalOuterJump_Linfty_L2 HS hL hu₀ hu DP.h_pos.le DP.R_pos
      DP.eps_nonneg DP.a_nonneg hσ hb₀ hb hB hU DP.a_eq DP.b_sq DP.R_eq DP.lam_eq
      hρ hρ₁ hq hd hda hk hlarge
  have hEq (s : ℝ) (hs : s∈Ioi ρ) : j s=Δ s :=
    physicalMellinExteriorRayJump_sub_one_eq_calibratedVerticalDelta (q:=q) (p:=p) (d:=d)
      (χ:=χ) DP (hρ.trans (mem_Ioi.mp hs)) hσ hp hsolve
  have hAlmost : Δ =ᵐ[volume.restrict (Ioi ρ)] j := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=ρ))] with s hs
    exact (hEq s hs).symm
  refine ⟨?_,(memLp_congr_ae (p:=∞) hAlmost).mp hInf,?_,
    (memLp_congr_ae (p:=2) hAlmost).mp hTwo,?_⟩
  · intro s hs
    rw [hEq s hs]
    exact hPoint s hs
  · intro s hs
    rw [hEq s hs]
    exact hMax s hs
  · calc
      (∫ s in Ioi ρ, ‖j s‖^2) = ∫ s in Ioi ρ, ‖Δ s‖^2 :=
        integral_congr_ae (hAlmost.symm.mono fun s hs => congrArg (fun x => ‖x‖^2) hs)
      _ ≤ _ := hSq

end

#print axioms Nuttall.DeficitI.actual_calibrated_exterior_jump_sub_one_Linfty_L2

end Nuttall.DeficitI
