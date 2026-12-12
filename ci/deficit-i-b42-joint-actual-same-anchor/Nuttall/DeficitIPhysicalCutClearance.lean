import Nuttall.DeficitIRightStripGlobalGraphRegular
import Nuttall.DeficitICurvedGraphComplement
import Nuttall.DeficitIMellinSaddleClearance

/-! Geometry of the actual completed D5 cut and the shrinking
Mellin analytic tube. No property of the outer logarithm is assumed. -/
namespace Nuttall.DeficitI.PhysicalCutClearance

open Complex Set Metric
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedGraphComplement
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.RightStripGlobalGraphRegular

noncomputable section

/-- The actual closed level graph, not an arbitrary cut and not the
post-cancellation lens contour. Xr is the fixed right anchor, not
the Mellin parameter X. -/
def actualPhysicalCut (p : PhaseParameterVector) (Xr : ℝ) : Set ℂ :=
  curvedCut (p 1) (closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr)

structure PhysicalCutGeometry (a δ Kmax : ℝ) (K : Set ℂ) : Prop where
  compact : IsCompact K
  nonempty : K.Nonempty
  pointwise : ∀ w ∈ K, a ≤ w.re ∧ δ ≤ ‖w‖ ∧ ‖w‖ ≤ Kmax

theorem PhysicalCutGeometry.infDist_zero_ge {a δ Kmax : ℝ} {K : Set ℂ}
    (H : PhysicalCutGeometry a δ Kmax K) :
    δ ≤ infDist (0:ℂ) K := by
  apply (le_infDist H.nonempty).mpr
  intro w hw
  simpa only [dist_zero_left] using (H.pointwise w hw).2.1

/-- Uniform clearance on the entire actual cut: the compact central
graph covers |Im w| ≤ b/2, and the remaining portions, including the
tips, have |Im w| ≥ b/2. Neither estimate assumes a > 0. -/
theorem actualPhysicalCut_uniform_geometry {C E Xr : ℝ} (hE : 0 ≤ E)
    (hX : RightAnchor C E Xr) :
    ∃ δ > 0, ∀ {p : PhaseParameterVector}, p ∈ saddleParamDomain C E →
      PhysicalCutGeometry (p 0) δ (Xr+endpointRMax C) (actualPhysicalCut p Xr) := by
  obtain ⟨s,hs,Hs⟩ := centralGraph_uniform_separation (C:=C) (E:=E) (X:=Xr)
    (δ:=(1/2:ℝ)) (by norm_num) hE hX
  let δ := min s (endpointBMin C E/2)
  have hδ : 0 < δ := lt_min hs (half_pos (endpointBMin_pos hE))
  refine ⟨δ,hδ,?_⟩
  intro p hp
  let a := p 0
  let b := p 1
  let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr
  obtain ⟨dp,ha,hb,_⟩ := saddleParamDomain_inputs hE hp
  have hbmin : endpointBMin C E ≤ b := by simpa [b, parameterLower] using hp.1.1 1
  have haX : a < Xr := by
    change p 0 < Xr
    linarith only [ha,hX.1,endpointRMax_pos C]
  have hχ : ContinuousOn χ (Icc (-b) b) := closedZeroCoordinate_continuousOn hE hX hp
  change PhysicalCutGeometry a δ (Xr+endpointRMax C) (curvedCut b χ)
  refine ⟨?_,?_,?_⟩
  · rw [curvedCut_eq_horizontalGraph]
    exact isCompact_horizontalGraph hχ
  · refine ⟨cartPoint a b,?_⟩
    change (cartPoint a b).im ∈ Icc (-b) b ∧ (cartPoint a b).re = χ (cartPoint a b).im
    rw [cartPoint_re,cartPoint_im]
    exact ⟨⟨by linarith only [dp.b_pos],le_rfl⟩,by simp [χ,closedZeroCoordinate,a,b]⟩
  · intro w hw
    have hy : w.im ∈ Icc (-b) b := hw.1
    have hRe : w.re = χ w.im := hw.2
    have hB : 0 < b := dp.b_pos
    have hXcoord : a ≤ χ w.im ∧ χ w.im ≤ Xr := by
      by_cases h : w.im = -b ∨ w.im = b
      · have : χ w.im = a := by
          unfold χ closedZeroCoordinate
          exact ite_eq_left (show w.im = -(p 1) ∨ w.im = p 1 from h)
        rw [this]
        exact ⟨le_rfl,haX.le⟩
      · have hy' : w.im ∈ Ioo (-b) b := ⟨lt_of_le_of_ne hy.1
          (fun e => h (Or.inl e.symm)),lt_of_le_of_ne hy.2 (fun e => h (Or.inr e))⟩
        have J := zeroCoordinate_spec dp haX hy' (hX.2 _ hp _ hy)
        rw [show χ w.im = _ from closedZeroCoordinate_eq_interior hy']
        exact ⟨J.1.1.le,J.1.2.le⟩
    refine ⟨hRe ▸ hXcoord.1,?_,?_⟩
    · by_cases hm : |w.im| ≤ b/2
      · let j : GraphParameter := (p,w.im/b)
        have hj : j ∈ centralParameterDomain C E (1/2) := by
          refine ⟨hp,?_⟩
          change -(1-(1/2:ℝ)) ≤ w.im/b ∧ w.im/b ≤ 1-(1/2:ℝ)
          have hh := abs_le.mp hm
          constructor
          · rw [le_div_iff₀ hB]
            linarith only [hh.1]
          · rw [div_le_iff₀ hB]
            linarith only [hh.2]
        have hjy : setHeight j = w.im := by
          change b*(w.im/b) = w.im
          field_simp [hB.ne']
        have hχj : χ w.im = centralGraphCoordinate Xr j := by
          have He := closedZeroCoordinate_eq_normalized (X:=Xr) hE
            (centralParameterDomain_subset (by norm_num : (0:ℝ)<1/2) hj)
          change χ (setHeight j) = _ at He
          rwa [hjy] at He
        calc
          δ ≤ s := min_le_left _ _
          s ≤ centralGraphCoordinate Xr j-p 0 := (Hs j hj).1
          _ ≤ w.re := by rw [← hχj,← hRe]; linarith only [dp.a_nonneg]
          _ ≤ ‖w‖ := Complex.re_le_norm w
      · calc
          δ ≤ endpointBMin C E/2 := min_le_right _ _
          _ ≤ b/2 := by linarith only [hbmin]
          _ ≤ |w.im| := (lt_of_not_ge hm).le
          _ ≤ ‖w‖ := Complex.abs_im_le_norm w
    · have hRe0 : 0 ≤ w.re := dp.a_nonneg.trans (hRe ▸ hXcoord.1)
      calc
        ‖w‖ ≤ |w.re|+|w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ Xr+endpointRMax C :=
          add_le_add (by rw [abs_of_nonneg hRe0,hRe]; exact hXcoord.2)
            ((abs_le.mpr hy).trans hb)

/-- The actual open metric tube, with no convexity asserted. -/
def physicalCutTube (K : Set ℂ) (r : ℝ) : Set ℂ := {w | infDist w K < r}

theorem isOpen_physicalCutTube (K : Set ℂ) (r : ℝ) : IsOpen (physicalCutTube K r) :=
  isOpen_lt (continuous_infDist_pt K) continuous_const

theorem subset_physicalCutTube {K : Set ℂ} {r : ℝ} (hr : 0 < r) :
    K ⊆ physicalCutTube K r := fun _ hz => by
  change infDist _ K < r
  rwa [infDist_zero_of_mem hz]

theorem PhysicalCutGeometry.tube_pointwise {a δ Kmax r : ℝ} {K : Set ℂ}
    (H : PhysicalCutGeometry a δ Kmax K) {w : ℂ} (hw : w ∈ physicalCutTube K r) :
    a-r ≤ w.re ∧ δ-r ≤ ‖w‖ ∧ ‖w‖ ≤ Kmax+r := by
  obtain ⟨s,hs,h⟩ := (infDist_lt_iff H.nonempty).mp hw
  rw [dist_eq_norm] at h
  obtain ⟨hRe,hnlo,hnhi⟩ := H.pointwise s hs
  have hre : s.re-w.re ≤ ‖w-s‖ := by
    rw [← Complex.sub_re, norm_sub_rev w s]
    exact Complex.re_le_norm _
  have hn := norm_sub_norm_le s w
  rw [norm_sub_rev s w] at hn
  have hn' := norm_sub_norm_le w s
  exact ⟨by linarith only [hRe,hre,h],by linarith only [hnlo,hn,h],
    by linarith only [hnhi,hn',h]⟩

/-- Fixed Szegő source balls are distinct from the shrinking Cauchy
disks. Inside the former, the distance from zero loses only δ/2,
even for their intersection with a Mellin half-plane. -/
theorem PhysicalCutGeometry.source_ball_norm {a δ Kmax : ℝ} {K : Set ℂ}
    (H : PhysicalCutGeometry a δ Kmax K)
    {s w : ℂ} (hs : s ∈ K) (hw : w ∈ ball s (δ/2)) :
    δ/2 ≤ ‖w‖ := by
  have h := mem_ball.mp hw
  rw [dist_eq_norm] at h
  have h₁ := (H.pointwise s hs).2.1
  have h₂ := norm_sub_norm_le s w
  rw [norm_sub_rev s w] at h₂
  linarith only [h,h₁,h₂]

/-- A common physical cut/tube package. M is a fixed tube-width multiple,
ρ the radius of the separate Cauchy disks, and P the required scaled
Mellin clearance. The guard clearance applies everywhere on Re ≥ a/2,
including to clipped fixed source balls that need not lie in the tube. -/
structure PhysicalCutTubeClearance (a δ Kmax d ρ M P : ℝ) (K : Set ℂ) : Prop where
  cut_geometry : PhysicalCutGeometry a δ Kmax K
  tube_radius_pos : 0 < M*ρ
  tube_open : IsOpen (physicalCutTube K (M*ρ))
  cut_subset : K ⊆ physicalCutTube K (M*ρ)
  tube_pointwise : ∀ w ∈ physicalCutTube K (M*ρ),
    a/2 ≤ w.re ∧ δ/2 ≤ ‖w‖ ∧ ‖w‖ ≤ Kmax+1
  guarded_disk_margin : P < d*(a/2-ρ)
  tube_disk_margin : P < d*(a-(M+1)*ρ)
  tube_disk_pointwise : ∀ w ∈ physicalCutTube K (M*ρ), ∀ z ∈ closedBall w ρ,
    P < ((d:ℂ)*z).re ∧ δ/2 ≤ ‖z‖ ∧ ‖z‖ ≤ Kmax+1

/-- All losses are explicit. In particular a shrinking tube does not
supply an increasing-radius disk at its left edge. -/
theorem PhysicalCutGeometry.tube_clearance
    {a δ Kmax d ρ M P : ℝ} {K : Set ℂ}
    (H : PhysicalCutGeometry a δ Kmax K)
    (hd : 0 ≤ d) (hρ : 0 < ρ) (hM : 0 < M)
    (hroom : M*ρ ≤ a/2)
    (hδ : (M+1)*ρ ≤ δ/2) (hupper : (M+1)*ρ ≤ 1)
    (hguard : P < d*(a/2-ρ)) :
    PhysicalCutTubeClearance a δ Kmax d ρ M P K := by
  have hp : 0 < M*ρ := mul_pos hM hρ
  have hmargin : P < d*(a-(M+1)*ρ) := hguard.trans_le
    (mul_le_mul_of_nonneg_left (by nlinarith only [hroom]) hd)
  refine ⟨H,hp,isOpen_physicalCutTube _ _,subset_physicalCutTube hp,?_,hguard,hmargin,?_⟩
  · intro w hw
    obtain ⟨hre,hlo,hhi⟩ := H.tube_pointwise hw
    exact ⟨by linarith only [hre,hroom],by nlinarith only [hlo,hδ,hρ.le],
      by nlinarith only [hhi,hupper,hρ.le]⟩
  · intro w hw z hz
    have Hdist := infDist_le_infDist_add_dist (x := z) (y := w) (s := K)
    have hzw := mem_closedBall.mp hz
    have hinf : infDist w K < M*ρ := hw
    have hz' : z ∈ physicalCutTube K ((M+1)*ρ) := by
      change infDist z K < (M+1)*ρ
      nlinarith only [Hdist,hinf,hzw]
    obtain ⟨hre,hlo,hhi⟩ := H.tube_pointwise hz'
    refine ⟨?_,by linarith only [hlo,hδ],by linarith only [hhi,hupper]⟩
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact hmargin.trans_le (mul_le_mul_of_nonneg_left hre hd)

/-- Logarithmic threshold for ρ = (log q)⁻². The final two terms
instantiate the existing Mellin scale lemma with a/2, c/2 and M=1. -/
def physicalCutTubeLogFloor (δ c κ M P : ℝ) : ℝ :=
  max 1 (max (2*M/c) (max (2*(M+1)/δ) (max (M+1)
    (max (2*(1:ℝ)/(c/2)) (3*(P+1)/((c/2)*κ))))))

theorem PhysicalCutGeometry.tube_clearance_log
    {q ε a δ Kmax κ c M P : ℝ} {K : Set ℂ}
    (H : PhysicalCutGeometry a δ Kmax K)
    (hq : 0 < q) (hδ : 0 < δ) (hc : 0 < c) (hκ : 0 < κ)
    (hM : 0 < M) (hP : 0 ≤ P)
    (ha : c/Real.log q ≤ a) (he : κ ≤ ε*Real.log q)
    (hQ : physicalCutTubeLogFloor δ c κ M P ≤ Real.log q) :
    c*κ*q/(Real.log q)^2 ≤ (4*q*ε)*(a/2-1/(Real.log q)^2) ∧
    PhysicalCutTubeClearance a δ Kmax (4*q*ε) (1/(Real.log q)^2) M P K := by
  let ℓ := Real.log q
  let ρ := 1/ℓ^2
  change max 1 (max (2*M/c) (max (2*(M+1)/δ) (max (M+1)
    (max (2*(1:ℝ)/(c/2)) (3*(P+1)/((c/2)*κ)))))) ≤ ℓ at hQ
  obtain ⟨h₁,hQ₁⟩ := max_le_iff.mp hQ
  obtain ⟨hroom,hQ₂⟩ := max_le_iff.mp hQ₁
  obtain ⟨hδroom,hQ₃⟩ := max_le_iff.mp hQ₂
  obtain ⟨hup,hQ₄⟩ := max_le_iff.mp hQ₃
  obtain ⟨hguard₁,hguard₂⟩ := max_le_iff.mp hQ₄
  have hℓ : 0 < ℓ := zero_lt_one.trans_le h₁
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hℓsq : ℓ ≤ ℓ^2 := by nlinarith only [mul_nonneg hℓ.le (sub_nonneg.mpr h₁)]
  have hre : M*ρ ≤ a/2 := by
    calc
      _ ≤ c/ℓ/2 := by
        change M*(1/ℓ^2) ≤ c/ℓ/2
        rw [mul_one_div, div_div]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have J := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hroom) hℓ.le
        nlinarith only [J]
      _ ≤ _ := by linarith only [ha]
  have hδr : (M+1)*ρ ≤ δ/2 := by
    change (M+1)*(1/ℓ^2) ≤ δ/2
    rw [mul_one_div]
    refine (div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_
    have J := (div_le_iff₀ hδ).mp hδroom
    have J' := mul_le_mul_of_nonneg_left hℓsq hδ.le
    linarith only [J,J']
  have hupr : (M+1)*ρ ≤ 1 := by
    change (M+1)*(1/ℓ^2) ≤ 1
    rw [mul_one_div,div_le_one (by positivity : 0 < ℓ^2)]
    exact hup.trans hℓsq
  have hhalf : (c/2)/ℓ ≤ a/2 := by
    rw [show (c/2)/ℓ = (c/ℓ)/2 by ring]
    linarith only [ha]
  obtain ⟨_,_,hscaled,hguard⟩ := mellin_scaled_radius_margin (a:=a/2) (c:=c/2) (M:=1)
    hq hℓ (half_pos hc) hκ he hhalf zero_le_one hP hguard₁ hguard₂
  have hε : 0 ≤ ε :=
    ((div_pos hκ hℓ).le).trans ((div_le_iff₀ hℓ).mpr he)
  have Hscale : 2*(c/2) = c := by ring
  exact ⟨by simpa only [one_mul,Hscale] using hscaled,
    H.tube_clearance (by positivity) hρ hM hre hδr hupr (by simpa only [one_mul] using hguard)⟩

/-- Membership of the actual saddle parameters in the already verified
compact phase family. The sign of a is not obtained from compactness:
the physical application below supplies it by its Mellin clearance. -/
theorem saddleParamDomain_of_physical_equations
    {C E a b u h R lam ε : ℝ}
    (hR : 0 < R) (hu : 0 < u) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (he : 0 ≤ ε) (heE : ε ≤ E)
    (hl : (1/2:ℝ) ≤ lam) (hL : lam ≤ 4/3)
    (hS : h = lam*R/(2+ε*R)) (hU : u = R-h) (hA : a = u-h)
    (hb₂ : b^2 = 4*u*h) (hs : 2/R = 1+ε*(Real.log u+1-C)) :
    (![a,b,u,h,R,lam,ε] : PhaseParameterVector) ∈ saddleParamDomain C E := by
  obtain ⟨hRL,hRU,huL,huU,hhL,hhU,hbL,hbU⟩ :=
    endpointSaddle_box hR hu hb he heE hl hL hS hU hb₂ hs
  have haU : a ≤ endpointRMax C := by
    linarith only [hA,huU,hhL,endpointHMin_pos (C:=C) (he.trans heE)]
  have heq₄ : h*(2+ε*R) = lam*R := (eq_div_iff (by positivity)).mp hS
  have heq₅ : 2=R*(1+ε*(Real.log (max (endpointUMin C) u)+1-C)) := by
    rw [max_eq_right huL,← hs]
    field_simp
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    fin_cases j <;> simp [parameterLower,ha,hbL,huL,hhL,hRL,he]
    simpa [one_div] using hl
  · intro j
    fin_cases j <;> simp [parameterUpper,haU,hbU,huU,hhU,hRU,hL,heE]
  · change (a = u-h) ∧ (b^2 = 4*u*h) ∧ (R = u+h) ∧
      (h*(2+ε*R) = lam*R) ∧ (2 = R*(1+ε*(Real.log (max (endpointUMin C) u)+1-C)))
    exact ⟨hA,hb₂,by linarith only [hU],heq₄,heq₅⟩

/-- One right anchor, distance from zero, and rank threshold work for
every actual physical saddle in π ≤ X ≤ A₀q. No prior membership in the
phase parameter box, nor positivity of a, is an additional input. -/
theorem actualPhysicalCut_tube_clearance_eventually_same_anchor
    {C A₀ k : ℝ} (hA₀ : 0 < A₀) (hk : 0 < k) (hk₁ : k < 1) :
    ∃ Xr δ : ℝ, 0 < δ ∧ RightAnchor C (mellinEpsilonUpper A₀) Xr ∧
    ∀ (M P : ℝ), 0 < M → 0 ≤ P →
    ∃ Q : ℕ, 0 < Q ∧
    ∀ q : ℕ, Q ≤ q → ∀ (hq : 0 < q) {X a b u h R lam : ℝ} (hX : 0 < X),
      Real.pi ≤ X → X ≤ A₀*(q:ℝ) →
      0<R → 0<u → 0≤b → (1/2:ℝ)≤lam → lam≤1+k/Real.log (q:ℝ) →
      let ε := (mellinW q X hq hX)⁻¹
      let ℓ := Real.log (q:ℝ)
      let p : PhaseParameterVector := ![a,b,u,h,R,lam,ε]
      h = lam*R/(2+ε*R) → u = R-h → a = u-h → b^2 = 4*u*h →
      2/R = 1+ε*(Real.log u+1-C) →
      p ∈ saddleParamDomain C (mellinEpsilonUpper A₀) ∧
      δ ≤ infDist (0:ℂ) (actualPhysicalCut p Xr) ∧
      mellinTipClearanceCoeff C A₀ k*mellinClearanceKappa k*(q:ℝ)/ℓ^2 ≤
        (4*(q:ℝ)*ε)*(a/2-1/ℓ^2) ∧
      PhysicalCutTubeClearance a δ (Xr+endpointRMax C)
        (4*(q:ℝ)*ε) (1/ℓ^2) M P (actualPhysicalCut p Xr) := by
  let c := mellinTipClearanceCoeff C A₀ k
  let κ := mellinClearanceKappa k
  let E := mellinEpsilonUpper A₀
  have hc : 0 < c := mellinTipClearanceCoeff_pos hA₀ hk hk₁
  have hκ : 0 < κ := by unfold κ mellinClearanceKappa; linarith
  have hE : 0 ≤ E := (mellinEpsilonUpper_pos hA₀).le
  obtain ⟨Xr,hXr⟩ := exists_rightAnchor C E hE
  obtain ⟨δ,hδ,Hcut⟩ := actualPhysicalCut_uniform_geometry hE hXr
  refine ⟨Xr,δ,hδ,hXr,?_⟩
  intro M P hM hP
  let H := max (mellinClearanceLogFloor C k) (physicalCutTubeLogFloor δ c κ M P)
  obtain ⟨Q,hQ⟩ := exists_nat_gt (Real.exp H)
  have hQpos : 0 < Q := by exact_mod_cast (Real.exp_pos H).trans hQ
  refine ⟨Q,hQpos,?_⟩
  intro q hqQ hq X a b u h R lam hX hπ hXA hR hu hb hl hLam ε ℓ p hS hU hA hb₂ hs
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqQ' : (Q:ℝ) ≤ q := by exact_mod_cast hqQ
  have hbig : H ≤ ℓ := by
    have H' := Real.log_le_log (Real.exp_pos H) (hQ.le.trans hqQ')
    simpa only [Real.log_exp] using H'
  have hL₁ : mellinClearanceLogFloor C k ≤ ℓ := (le_max_left _ _).trans hbig
  have hL₂ : physicalCutTubeLogFloor δ c κ M P ≤ ℓ := (le_max_right _ _).trans hbig
  obtain ⟨hle,he,heE,hε,_,ha⟩ :=
    mellinSaddle_tip_clearance hA₀ hk hk₁ hq hX hπ hXA hL₁ hR hu hb hl hLam hS hU hA hb₂ hs
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hle
  have ha₀ : 0 < a := (div_pos hc hℓ).trans_le ha
  have h3 : 3*k ≤ ℓ := (le_max_left _ _).trans ((le_max_right _ _).trans hL₁)
  have hLam' : lam ≤ 4/3 := by
    have J : k/ℓ ≤ 1/3 := (div_le_iff₀ hℓ).mpr (by linarith only [h3])
    linarith only [hLam,J]
  have hp : p ∈ saddleParamDomain C E :=
    saddleParamDomain_of_physical_equations hR hu hb ha₀.le he.le heE hl hLam' hS hU hA hb₂ hs
  have G := Hcut hp
  exact ⟨hp,G.infDist_zero_ge,G.tube_clearance_log hq' hδ hc hκ hM hP ha hε hL₂⟩

/-- The fixed-width call is the compatibility projection of the same anchor. -/
theorem actualPhysicalCut_tube_clearance_eventually
    {C A₀ k M P : ℝ} (hA₀ : 0 < A₀) (hk : 0 < k) (hk₁ : k < 1)
    (hM : 0 < M) (hP : 0 ≤ P) :
    ∃ Xr δ : ℝ, 0 < δ ∧ RightAnchor C (mellinEpsilonUpper A₀) Xr ∧
    ∃ Q : ℕ, 0 < Q ∧
    ∀ q : ℕ, Q ≤ q → ∀ (hq : 0 < q) {X a b u h R lam : ℝ} (hX : 0 < X),
      Real.pi ≤ X → X ≤ A₀*(q:ℝ) →
      0<R → 0<u → 0≤b → (1/2:ℝ)≤lam → lam≤1+k/Real.log (q:ℝ) →
      let ε := (mellinW q X hq hX)⁻¹
      let ℓ := Real.log (q:ℝ)
      let p : PhaseParameterVector := ![a,b,u,h,R,lam,ε]
      h = lam*R/(2+ε*R) → u = R-h → a = u-h → b^2 = 4*u*h →
      2/R = 1+ε*(Real.log u+1-C) →
      p ∈ saddleParamDomain C (mellinEpsilonUpper A₀) ∧
      δ ≤ infDist (0:ℂ) (actualPhysicalCut p Xr) ∧
      mellinTipClearanceCoeff C A₀ k*mellinClearanceKappa k*(q:ℝ)/ℓ^2 ≤
        (4*(q:ℝ)*ε)*(a/2-1/ℓ^2) ∧
      PhysicalCutTubeClearance a δ (Xr+endpointRMax C)
        (4*(q:ℝ)*ε) (1/ℓ^2) M P (actualPhysicalCut p Xr) := by
  obtain ⟨Xr,δ,hδ,hXr,H⟩ := actualPhysicalCut_tube_clearance_eventually_same_anchor (C:=C) hA₀ hk hk₁
  exact ⟨Xr,δ,hδ,hXr,H M P hM hP⟩

end
end Nuttall.DeficitI.PhysicalCutClearance

#print axioms Nuttall.DeficitI.PhysicalCutClearance.actualPhysicalCut_tube_clearance_eventually_same_anchor
