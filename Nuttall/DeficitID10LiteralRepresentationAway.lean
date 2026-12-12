import Nuttall.DeficitID10ActualStoppedPointNonzero

/-! The stopped proof only needs representation at its actual probes,
and on the far real tail. Values of the total evaluator on a removed
internal interface need not be its analytic representative. This
adapter fills those values using the exact same physical density; no
jump, matrix, source chart, or orientation of the true contour changes. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator BigOperators

set_option autoImplicit false

namespace D10NativeBoundaryData

variable {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
  {R : D8StoppedArcRefinement N} {q ρ b : ℝ} {Sasm : Set ℂ} {H : ℂ → D8Row}

/-- The same integral in the original representation, with its
same Hminus, signed tangent and Delta, independent of point values
assigned to H on internal exceptional sets. -/
def literalIntegral (D : D10NativeBoundaryData E N R q ρ b Sasm H) (z : ℂ) : D8Row :=
  WithLp.toLp 2 (fun k : Fin 2 =>
    ∑ j, ∫ s in (d10StoppedSource E N R j).support,
      (cauchyArcCauchyScale (d10StoppedOrientation D.circle D.kind j : ℂ) *
        ((d10StoppedSource E N R j).tangent s/((d10StoppedSource E N R j).point s-z))) *
        (d8RowMul (D.Hminus j s) (D.Δ j s)).ofLp k)

/-- Change only the evaluator at target points, not any true
source density or certified native operator. The same sequence
is used on both sides at almost every native arclength point. -/
def of_eventually_eq_on_normal_probes
    (D : D10NativeBoundaryData E N R q ρ b Sasm H) (H' : ℂ → D8Row)
    (hEq : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 →
        ∀ᶠ n in atTop,
        H (d10StoppedProbe D.circle D.kind τ (D.κ n) i s)=
          H' (d10StoppedProbe D.circle D.kind τ (D.κ n) i s)) :
    D10NativeBoundaryData E N R q ρ b Sasm H' where
  circle := D.circle
  kind := D.kind
  hCircle := D.hCircle
  T := D.T
  aL := D.aL
  aV := D.aV
  Ap := D.Ap
  Am := D.Am
  BL := D.BL
  BV := D.BV
  C := D.C
  B := D.B
  certificate := D.certificate
  hq := D.hq
  hL := D.hL
  hb := D.hb
  hAp := D.hAp
  hBL := D.hBL
  hBV := D.hBV
  hradius := D.hradius
  haL := D.haL
  haV := D.haV
  hthreshold := D.hthreshold
  hlarge := D.hlarge
  κ := D.κ
  hκ := D.hκ
  Hplus := D.Hplus
  Hminus := D.Hminus
  Δ := D.Δ
  hCases := D.hCases
  hAnch := D.hAnch
  hMiss := D.hMiss
  hFin := D.hFin
  hMeas := D.hMeas
  hPlus := by
    intro i k
    filter_upwards [D.hPlus i k,hEq i] with s hLimit hs
    apply hLimit.congr'
    exact (hs 1 (Or.inl rfl)).mono (fun _ hn => congrArg (fun M : D8Row => M.ofLp k) hn)
  hMinus := by
    intro i k
    filter_upwards [D.hMinus i k,hEq i] with s hLimit hs
    apply hLimit.congr'
    exact (hs (-1) (Or.inr rfl)).mono (fun _ hn => congrArg (fun M : D8Row => M.ofLp k) hn)
  hJump := D.hJump

/-- Correct the representative only on Bad. In particular, this
does not assert that the original point values on Bad are analytic. -/
def completedRows
    (D : D10NativeBoundaryData E N R q ρ b Sasm H) (Bad : Set ℂ) (z : ℂ) : D8Row := by
  classical
  exact if z∈Bad then D.literalIntegral z else H z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Representation off the true contour and an explicit set of
internal interfaces suffices. Avoidance of Bad by the common
sequential probes is separately required, not inferred from
avoidance of Sasm. The traces and the entire density are unchanged. -/
theorem zero_outside_contour_and_internal_interfaces
    (D : D10NativeBoundaryData E N R q ρ b Sasm H) (Bad : Set ℂ)
    (hAvoid : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ n in atTop,
        d10StoppedProbe D.circle D.kind τ (D.κ n) i s∉Bad)
    (hRepAway : ∀ (k : Fin 2) z, z∉Sasm → z∉Bad →
      (H z).ofLp k=(D.literalIntegral z).ofLp k) :
    ∀ z∉Sasm∪Bad, H z=0 := by
  classical
  let H' := D.completedRows Bad
  have hEq : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ n in atTop,
        H (d10StoppedProbe D.circle D.kind τ (D.κ n) i s)=
          H' (d10StoppedProbe D.circle D.kind τ (D.κ n) i s) := by
    intro i
    filter_upwards [hAvoid i] with s hs
    intro τ hτ
    filter_upwards [hs τ hτ] with n hn
    simp only [H',completedRows,if_neg hn]
  let D' := D.of_eventually_eq_on_normal_probes H' hEq
  have hRep' : D'.LiteralRepresentation := by
    intro k z hz
    have hValue : (H' z).ofLp k=(D.literalIntegral z).ofLp k := by
      by_cases hzB : z∈Bad
      · simp only [H',completedRows,if_pos hzB]
      · simpa only [H',completedRows,if_neg hzB] using hRepAway k z hz hzB
    have hSame : D'.literalIntegral z=D.literalIntegral z := rfl
    have hNative : (H' z).ofLp k=(D'.literalIntegral z).ofLp k := by
      rw [hSame]
      exact hValue
    exact hNative
  intro z hz
  have hzS : z∉Sasm := fun hs => hz (Or.inl hs)
  have hzB : z∉Bad := fun hb => hz (Or.inr hb)
  simpa only [H',completedRows,if_neg hzB] using D'.zero_of_literalRepresentation hRep' z hzS

end D10NativeBoundaryData

namespace D10ActualStoppedContour

open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.OuterLog

/-- Physical indexed receipts allowing a separately tracked internal
exceptional set. It is never added to the integration contour. -/
def LiteralBoundaryReceiptsAway
    (G : D10ActualStoppedContour) (Bad : Set ℂ) (q p : ℕ)
    (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (ell : ℂ) : Prop :=
  ∀ c : Fin p → ℂ, c ≠ 0 → D10LiteralMomentZero q p a b d ε χ c →
    ∃ β : ℝ, ∃ D : D10NativeBoundaryData G.E G.N G.R (q : ℝ) ρ β G.Sasm
      (G.H q p a b u h R lam d ε ρ χ ell c),
      (∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource G.E G.N G.R i).support,
        ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ n in atTop,
          d10StoppedProbe D.circle D.kind τ (D.κ n) i s∉Bad) ∧
      (∀ (k : Fin 2) z, z∉G.Sasm → z∉Bad →
        (G.H q p a b u h R lam d ε ρ χ ell c z).ofLp k=(D.literalIntegral z).ofLp k)

set_option maxHeartbeats 1200000 in
/-- The terminal contradiction evaluates the original stopped
function on the real tail, not its completed interior point values. -/
theorem wronskian_ne_zero_of_literalBoundaryReceiptsAway
    (G : D10ActualStoppedContour) (Bad : Set ℂ)
    (hTailAvoid : ∀ᶠ x : ℝ in atTop, (x:ℂ)∉Bad)
    {q : ℕ} (hq : 0 < q) (p : ℕ) (t : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t)) {a b u h R Xr δ L M : ℝ} :
    let X := Real.pi*Real.exp (4*t)
    let lam := (p:ℝ)/(q:ℝ)
    let ε := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let χ := closedZeroCoordinate a b u h R lam ε Xr
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let ell := upperVerticalGConstant a u h R lam ε
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    G.LiteralBoundaryReceiptsAway Bad q p a b u h R lam d ε ρ χ ell →
    wronskian (psi (2*q)) p t ≠ 0 := by
  intro X lam ε d ρ χ Kmax U ell HT HS hReady
  refine d10_actual_mellin_tube_wronskian_ne_zero_of_same_H_receipts
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
    hq p t hX (G.Sasm∪Bad) (G.H q p a b u h R lam d ε ρ χ ell) HT HS ?_
  intro c hc hMom
  obtain ⟨β,D,hAvoid,hRep⟩ := hReady c hc hMom
  refine ⟨D.zero_outside_contour_and_internal_interfaces Bad hAvoid hRep,?_⟩
  have hRaw := d8ActualStoppedH_real_raw_none_of_native_carrier G.E G.N G.R G.Lip
    G.hLip G.hOut G.Q G.F q p a b u h R lam d ε ρ χ HS.graph.graph_cont c ell G.hSasm
  filter_upwards [hRaw,hTailAvoid] with x hx hxb
  exact ⟨fun hu => hu.elim hx.1 hxb,hx.2⟩

end D10ActualStoppedContour

end Nuttall.DeficitI
