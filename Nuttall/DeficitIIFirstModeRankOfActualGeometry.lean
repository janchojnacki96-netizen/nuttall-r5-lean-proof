import Nuttall.DeficitIIFirstModeMomentTransport
import Nuttall.DeficitIIFirstModeHomogeneousTerminal
import Nuttall.DeficitID10ActualNativeGeometryContour

namespace Nuttall.DeficitII
open Complex Set MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open RightStripBoundary LensEndpointActualLift
open SzegoLocalTubeBound SzegoRegularizedTrace LensHorizontalOverlap
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4200000 in
/-- Build the actual rank before choosing a putative kernel vector.
Monomial integrability and transport are both computed by the literal
first-mode contour theorem, on the same initial Mellin line. -/
def firstMode_rank_of_actual_geometry
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : RightStripBoundary.PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    {q p : ℕ} (hq : 0 < q)
    {d x₀ u h R lam L Kmax : ℝ} (hu : 0 < u) (hh : 0 < h)
    (hb₂ : (par 1)^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hL : 0 ≤ L) (hd : 144 ≤ d) (he : 0 < ε)
    (hdom : 1 < d*x₀) (heM : ε*(max |par 0| |x₀|+1) ≤ 2)
    (graph : SzegoData (par 0) (par 1) X L 1
      (supportCut par X) (deriv (supportCut par X)) (fun w : ℂ => w) univ)
    (hder : ∀ y ∈ Ioo (-(par 1)) (par 1),
      HasDerivAt (supportCut par X) (deriv (supportCut par X) y) y)
    (hCut : curvedCut (par 1) (supportCut par X) ⊆ Complex.slitPlane)
    (hK : ∀ z ∈ curvedCut (par 1) (supportCut par X), ‖z‖ ≤ Kmax) :
    FirstModeRankInput q p d ε x₀ := by
  let χ := supportCut par X
  have heA : ε*(|par 0|+1) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (show |par 0|+1 ≤ max |par 0| |x₀|+1 by
      linarith only [le_max_left |par 0| |x₀|]) he.le).trans heM
  have hMom (j : ℕ) :=
    firstModeMonomial_transport (L := L) hq hd he graph.height_pos hdom heM hL
      graph.graph_cont ⟨graph.left_end,graph.right_end⟩ hder graph.graph_deriv_bound hCut j
  refine {
    G := J.contour
    a := par 0
    b := par 1
    u := u
    h := h
    R := R
    lam := lam
    Xr := X
    L := L
    Kmax := Kmax
    χ := χ
    ell := upperVerticalGConstant (par 0) u h R lam ε
    hu := hu
    hh := hh
    hb₂ := hb₂
    hDegree := hDegree
    hL := hL
    heM := heA
    graph := graph
    cutSlit := hCut
    cutBound := hK
    radius_eq := fun tip => (J.frame tip).radius
    tip_eq := ?_
    monomial_integrable := fun j => (hMom j).1
    monomial_transport := fun j => (hMom j).2 }
  intro tip
  change (J.frame tip).E.chart.tip = _
  rw [(J.frame tip).center]
  cases tip <;> apply Complex.ext <;>
    simp [d8CircleCenter,cauchyD8CircleCenter,cartPoint,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im]

end
end Nuttall.DeficitII
