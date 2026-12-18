import Nuttall.DeficitIRegionCoverage
import Nuttall.DeficitIPhysicalVerticalOuterBound
import Mathlib.Tactic

/-! Uniform scalar B44b absorption for the literal indexed data.
The guard is selected only after Xr, δ and L; there is no new
chart, source contour or Szegő witness. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.PhysicalVerticalOuterBound Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.SzegoPhysicalTube

noncomputable section

set_option autoImplicit false

/-- Installs the exact scalar and box inputs of B44b eventually,
with the canonical indexed X, λ, χ, d and radius. The given HT
is preserved (no existential choice of a new right anchor). -/
theorem exists_actual_exterior_vertical_absorption (Xr δ L : ℝ) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E := mellinEpsilonUpper 1400
    let B₀ := endpointRMax C
    let U₀ := 2*B₀
    let u₀ := endpointUMin C
    let b₀ := endpointBMin C E
    let Kmax := Xr+B₀
    let G := physicalSzegoValueCap δ Kmax
    let θ := 8*szegoInfinityExponentCap G L*Real.sqrt (1+2*B₀)
    let c := exteriorRayDecayCoeff u₀ U₀ b₀ B₀
    ∃ Q : ℕ, 0<Q ∧ ∀ q : ℕ, Q≤q →
    ∀ (hq : 0<q) (t : ℝ), 0 ≤ t →
    ∀ (hX : 0<thetaScale t) (p : ℕ) (a b u h R M : ℝ),
      let X := thetaScale t
      let lam := (p:ℝ)/(q:ℝ)
      let ε := (mellinW q X hq hX)⁻¹
      let d := 4*(q:ℝ)*ε
      let ρ := 1/(Real.log (q:ℝ))^2
      let χ := closedZeroCoordinate a b u h R lam ε Xr
      let k := c*((q:ℝ)*ε)
      (![a,b,u,h,R,lam,ε] : PhaseParameterVector) ∈ saddleParamDomain C E →
      PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
      PhaseData a b u h R lam ε ∧ (q:ℝ)*lam=(p:ℝ) ∧ 1<q ∧ 0<d ∧
        0<ρ ∧ ρ≤1 ∧ 128≤d*a ∧ 0<u₀ ∧ u₀≤u ∧ 0<b₀ ∧ b₀≤b ∧
        b≤B₀ ∧ u+h+a≤U₀ ∧ 4≤k ∧ θ≤k*ρ^2 := by
  intro C E B₀ U₀ u₀ b₀ Kmax G θ c
  let κ := (1/2:ℝ)
  have hκ : 0<κ := by dsimp [κ]; norm_num
  have hκ₁ : κ<1 := by dsimp [κ]; norm_num
  have hE : 0≤E := (mellinEpsilonUpper_pos (by norm_num : (0:ℝ)<1400)).le
  have hB : 0<B₀ := endpointRMax_pos C
  have hu₀ : 0<u₀ := endpointUMin_pos C
  have hb₀ : 0<b₀ := endpointBMin_pos hE
  have hc : 0<c := exteriorRayDecayCoeff_pos (U:=U₀) hu₀ hb₀ hB.le
  obtain ⟨Qε, hQε, hlower⟩ := mellinW_inv_mul_log_eventually hκ₁
  let m := max 1 (720*max 4 θ/(c*κ))
  obtain ⟨Qℓ, hQℓ⟩ := exists_nat_gt (Real.exp m)
  refine ⟨max Qε Qℓ,hQε.trans_le (le_max_left _ _),?_⟩
  intro q hmin hq t ht hX p a b u h R M X lam ε d ρ χ k hp HT
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hQεq : Qε≤q := (le_max_left _ _).trans hmin
  have hQℓq : (Qℓ:ℝ)≤q := by
    exact_mod_cast ((le_max_right Qε Qℓ).trans hmin : Qℓ≤q)
  have hlog : m≤Real.log (q:ℝ) := by
    have H := Real.log_le_log (Real.exp_pos m) (hQℓ.le.trans hQℓq)
    simpa only [Real.log_exp] using H
  have hlog₁ : 1≤Real.log (q:ℝ) := (le_max_left _ _).trans hlog
  have hlog₀ : 0<Real.log (q:ℝ) := zero_lt_one.trans_le hlog₁
  have hq₁ : 1<q := by
    have h1 : (1:ℝ)<q := by
      by_contra! H
      have H' := Real.log_le_log hqR H
      rw [Real.log_one] at H'
      exact (not_le_of_gt hlog₀) H'
    exact_mod_cast h1
  have hπ : Real.pi≤X := by
    unfold X thetaScale
    exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp (by linarith only [ht]))
  have hκq : κ≤ε*Real.log (q:ℝ) := hlower q hQεq hq hX hπ
  have hBudget : 4≤k ∧ θ≤k*ρ^2 :=
    verticalOuter_absorption_budget_log_radius hqR hlog₁ hc hκ hκq
      ((le_max_right _ _).trans hlog)
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hρ : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos hlog₀)
  have hρ₁ : ρ≤1 := by
    change 1/(Real.log (q:ℝ))^2≤1
    exact (div_le_one (by positivity)).mpr (by nlinarith only [hlog₁,sq_nonneg (Real.log (q:ℝ)-1)])
  obtain ⟨DPraw,haBraw,hbBraw,hRBraw⟩ := saddleParamDomain_inputs hE hp
  have DP : PhaseData a b u h R lam ε := DPraw
  have haB : a≤B₀ := haBraw
  have hbB : b≤B₀ := hbBraw
  have hRB : R≤B₀ := hRBraw
  have hu : u₀≤u := by simpa [parameterLower,u₀] using hp.1.1 2
  have hb : b₀≤b := by simpa [parameterLower,b₀] using hp.1.1 1
  have hU : u+h+a≤U₀ := by
    change u+h+a≤2*B₀
    linarith only [DP.R_eq,haB,hRB]
  have hda : (128:ℝ)≤d*a := HT.guarded_disk_margin.le.trans
    (mul_le_mul_of_nonneg_left (by linarith only [DP.a_nonneg,hρ]) hd.le)
  have hDeg : (q:ℝ)*lam=(p:ℝ) := by
    dsimp [lam]
    field_simp [hqR.ne'] <;> ring
  exact ⟨DP,hDeg,hq₁,hd,hρ,hρ₁,hda,hu₀,hu,hb₀,hb,hbB,hU,hBudget.1,hBudget.2⟩

end

#print axioms Nuttall.DeficitI.exists_actual_exterior_vertical_absorption

end Nuttall.DeficitI
