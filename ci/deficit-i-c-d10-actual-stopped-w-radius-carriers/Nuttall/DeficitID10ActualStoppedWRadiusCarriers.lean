import Nuttall.DeficitID10ActualNativeGeometryPackedStoppedW

/-! Carry a literal supplied radius on the same actual stopped point.
The scalar saddle and the fixed preallocation are the existing ones.
No estimate, contour, phase, or additional choice is introduced. -/

namespace Nuttall.DeficitI

open Complex Set
open CurvedRoot LowerEndpointGraph OuterLog LensEndpointActualLift
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube

noncomputable section
set_option autoImplicit false

/-- The physical tube fields of the packed construction, indexed
by the radius already present in the actual native geometry. -/
structure D10StoppedWPhysicalReceiptsAtRadius
    (S : D10StoppedWScales) {n p : ℕ} {t : ℝ} (P : D10StoppedWPoint n p t) (ρ : ℝ) : Prop where
  hDom : P.par ∈ saddleParamDomain D10StoppedWScales.Cbox D10StoppedWScales.Ebox
  hSolve : 2/P.R = 1+P.ε*(Real.log P.u+1-D10StoppedWScales.Cbox)
  hda : 128 ≤ P.d*P.a
  HT : PhysicalCutTubeClearance P.a S.δ S.Kmax P.d ρ S.M 128 (curvedCut P.b (P.cut S))
  HS : SzegoLocalTubeData P.a P.b S.Xr S.L (S.δ/2) (physicalSzegoDerivativeCap S.δ)
    S.Gcap (P.cut S) (deriv (P.cut S)) (weightLog P.d)
    (physicalCutTube (curvedCut P.b (P.cut S)) (S.M*ρ))
    (physicalWeightLogDomain P.d) (physicalSzegoGuard P.a)

def D10StoppedWPhysicalReceipts.toAtRadius
    {S : D10StoppedWScales} {n p : ℕ} {t : ℝ} {P : D10StoppedWPoint n p t}
    (H : D10StoppedWPhysicalReceipts S P) : D10StoppedWPhysicalReceiptsAtRadius S P P.ρ :=
  ⟨H.hDom,H.hSolve,H.hda,H.HT,H.HS⟩

namespace D10StoppedWNative

variable {S : D10StoppedWScales} {n p : ℕ} {t : ℝ} {P : D10StoppedWPoint n p t}

abbrev gLAtRadius (G : D10StoppedWNative S P) (ρ : ℝ) (right : Bool) : ℝ → ℝ :=
  d10NativeLowerGraph S.Q G.Z ρ (P.cut S) right

abbrev gCAtRadius (S : D10StoppedWScales) (P : D10StoppedWPoint n p t)
    (ρ : ℝ) (right : Bool) : ℝ → ℝ :=
  d10NativeCenterGraph ρ (P.cut S) right

abbrev gUAtRadius (G : D10StoppedWNative S P) (ρ : ℝ) (right : Bool) : ℝ → ℝ :=
  d10NativeUpperGraph S.Q G.Z ρ (P.cut S) right

end D10StoppedWNative

/-- Forget no part of the native bundle when the physically chosen
radius is not the original square logarithmic radius. In particular
the matrix is taken from this very J, before any coefficient. -/
def D10ActualNativeGeometry.toStoppedWNativeAtRadius
    {Xr rExtra R₀ δ L ρ : ℝ} {n p : ℕ} {t : ℝ}
    (S : D10ActualOuterScales D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr rExtra)
    (UC : D8CentralNativeUniformData D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr R₀)
    (hL : 0 ≤ L) (P : D10StoppedWPoint n p t) {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry S.Q S.dlo S.dhi Xr ρ R₀ UC.speedCap UC.countCap P.par circle) :
    D10StoppedWNative (d10StoppedWScales_of_actual_outerScales S UC δ L hL) P :=
  let G := J.contour
  { E := G.E
    F := G.F
    F₁ := fun tip => d10FrameDeriv P.par tip (G.E tip).chart.tip
    F₂ := fun tip => d10FrameSecond P.par tip (G.E tip).chart.tip
    N := G.N
    W := G.R
    D := fun tip => (J.frame tip).D
    Vm := d10NativeMiddleSpeed S.Q R₀ UC.speedCap
    stop := fun tip => if tip then J.stopU else J.stopL
    circle := circle
    Sasm := G.Sasm
    T₀ := Classical.choose J.matrix }

theorem D10ActualNativeGeometry.toStoppedWNativeAtRadius_square
    {Xr rExtra R₀ δ L : ℝ} {n p : ℕ} {t : ℝ}
    (S : D10ActualOuterScales D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr rExtra)
    (UC : D8CentralNativeUniformData D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr R₀)
    (hL : 0 ≤ L) (P : D10StoppedWPoint n p t) {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry S.Q S.dlo S.dhi Xr P.ρ R₀ UC.speedCap UC.countCap P.par circle) :
    J.toStoppedWNativeAtRadius S UC (δ:=δ) hL P = J.toStoppedWNative S UC (δ:=δ) hL P := rfl

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10StoppedWPhysicalReceipts.toAtRadius
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.toStoppedWNativeAtRadius_square
