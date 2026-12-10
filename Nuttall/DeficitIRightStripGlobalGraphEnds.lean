import Nuttall.DeficitIRightStripGlobalGraph
import Nuttall.DeficitIPhysicalChartInwardCollar
import Nuttall.DeficitIUniformLiftedPhase

/-! Exact identification of the negative Airy chart ray with the true
global D5 phase graph. No choice of the sign of a square root is needed
for the real zero condition: it exchanges the two physical sheets. -/
namespace Nuttall.DeficitI.RightStripGlobalGraphEnds

open Complex Set Filter MeasureTheory Metric
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.EndpointNegativeRay
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open scoped Topology

noncomputable section

private theorem tip_root_data {a b σ : ℝ} (hb : 0<b) (hσ : σ=1 ∨ σ= -1) :
    let A := endpointPoint a b σ
    let c := 2*(A-(a:ℂ))
    let B₀ := endpointFactor b σ
    A.re=a ∧ A.im=σ*b ∧ (A-(a:ℂ))^2=-(b:ℂ)^2 ∧ c≠0 ∧ B₀^2=c := by
  intro A c B₀
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · rcases hσ with E|E <;> apply Complex.ext <;>
      simp [A,endpointPoint,E,pow_two,Complex.mul_re,Complex.mul_im] <;> ring
  · intro E
    have H := congrArg Complex.im E
    rcases hσ with Eσ|Eσ <;> simp [c,A,endpointPoint,Eσ,Complex.mul_im] at H <;> linarith
  · rcases hσ with E|E <;> apply Complex.ext <;>
      simp [A,c,B₀,endpointFactor,endpointPoint,E,pow_two,Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [Real.sq_sqrt hb.le]

private theorem half_power_sq (ξ : ℂ) : (ξ ^ ((1/2:ℝ):ℂ))^2=ξ := by
  by_cases h : ξ=0
  · rw [h,Complex.zero_cpow (by norm_num)]; norm_num
  · rw [Complex.cpow_def_of_ne_zero h,pow_two,← Complex.exp_add,
      show Complex.log ξ*((1/2:ℝ):ℂ)+Complex.log ξ*((1/2:ℝ):ℂ)=Complex.log ξ by push_cast; ring,
      Complex.exp_log h]

/-- At every regular point in the true strip, a local physical lift
with zero real phase entails exactly the same zero in the completed
right-hand phase. A sign swap of the root is dealt with explicitly. -/
theorem lifted_phase_re_zero_imp_rightStrip {a b u h R lam ε σ : ℝ} {w v : ℂ}
    (hb : 0<b) (hσ : σ=1 ∨ σ= -1) (hy : w.im∈Ioo (-b) b)
    (hv : v^2=w-endpointPoint a b σ)
    (hΦ : let A := endpointPoint a b σ
      let c := 2*(A-(a:ℂ))
      let B₀ := endpointFactor b σ
      (physicalLocalPhase a u h R lam ε A c B₀ v).re=0) :
    (closedRightStripPhase a b u h R lam ε w).re=0 := by
  let A := endpointPoint a b σ
  let c := 2*(A-(a:ℂ))
  let B₀ := endpointFactor b σ
  let ξ := w-A
  obtain ⟨hAr,hAi,hA,hc,hB⟩ := tip_root_data (a:=a) hb hσ
  have hξ : 1+ξ/c≠0 := by
    intro E
    have H := (div_eq_iff hc).mp (show ξ/c= -1 by linear_combination E)
    have H' := congrArg Complex.im (show w=A-c by unfold ξ at H; linear_combination H)
    change w.im=(A-c).im at H'
    have HI : c.im=2*(σ*b) := by simp [c,A,endpointPoint,Complex.mul_im]
    rw [Complex.sub_im,hAi,HI] at H'
    rcases hσ with Eσ|Eσ <;> rw [Eσ] at H' <;> linarith only [H',hy.1,hy.2]
  let T := v*rootFactor c B₀ ξ
  have hT : T^2=radicand a b w := by
    unfold T
    rw [mul_pow,hv,show w-endpointPoint a b σ=ξ from rfl,rootFactor_square hc hB hξ]
    unfold ξ radicand
    change (w-A)*(2*(A-(a:ℂ))+(w-A))=(w-(a:ℂ))^2+(b:ℂ)^2
    linear_combination -hA
  have hMatch : physicalLocalPhase a u h R lam ε A c B₀ v =
      phaseWithRoot a u h R lam ε w T := by
    unfold physicalLocalPhase liftedG liftedSheet phaseWithRoot rootSheet T
    have E : A+v^2=w := by rw [hv]; change A+(w-A)=w; ring
    rw [E,hv,show w-endpointPoint a b σ=ξ from rfl]
    ring_nf
  change (physicalLocalPhase a u h R lam ε A c B₀ v).re=0 at hΦ
  rw [hMatch] at hΦ
  have hEither : T=stripRoot a b w ∨ T= -stripRoot a b w := by
    have H : (T-stripRoot a b w)*(T+stripRoot a b w)=0 := by
      linear_combination hT-(stripRoot_data (a:=a) hy).1
    exact (mul_eq_zero.mp H).imp sub_eq_zero.mp (fun h => eq_neg_of_add_eq_zero_left h)
  have heq : phaseWithRoot a u h R lam ε w (stripRoot a b w) =
      rightLocalPhase a b u h R lam ε w := by
    simp [phaseWithRoot,rootSheet,rightLocalPhase,sub_eq_add_neg]
  rw [closedRightStripPhase_eq hy,rightStripPhase_re_eq_local,← heq]
  rcases hEither with h | h
  · rwa [h] at hΦ
  · rw [h,phaseWithRoot_neg,Complex.neg_re] at hΦ
    linarith

/-- An exactly negative chart value implies real phase zero on the
physical right sheet. The lifted radius is tested on the actual point. -/
theorem negative_chart_imp_rightStrip {a b u h R lam ε σ r t : ℝ} {w : ℂ}
    (hb : 0<b) (hσ : σ=1 ∨ σ= -1) (hr : 0<r) (ht : 0<t)
    (hy : w.im∈Ioo (-b) b) :
    let A := endpointPoint a b σ
    let c := 2*(A-(a:ℂ))
    let B₀ := endpointFactor b σ
    let H := endpointH c B₀ (fun ξ => phaseM u h R ε (A+ξ))
    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let Φ := physicalLocalPhase a u h R lam ε A c B₀
    (∀ v∈ball (0:ℂ) r, coverL H κ v^3= -(3/4:ℂ)*Φ v) →
    ‖w-A‖<r^2 →
    chartL H κ (w-A)= -(t:ℂ) →
    (closedRightStripPhase a b u h R lam ε w).re=0 := by
  intro A c B₀ H κ Φ hCube hdist hChart
  let v : ℂ := (w-A)^((1/2:ℝ):ℂ)
  have hv : v^2=w-A := half_power_sq (w-A)
  have hn := congrArg norm hv
  rw [norm_pow] at hn
  have hvR : v∈ball (0:ℂ) r := by
    rw [mem_ball_iff_norm,sub_zero]
    have K : ‖v‖^2<r^2 := hn.trans_lt hdist
    exact (sq_lt_sq₀ (norm_nonneg v) hr.le).mp K
  have hsq : coverL H κ v^2= -(t:ℂ) := by rw [coverL_square,hv,hChart]
  have hZ := negative_square_cube_re_zero ht hsq
  rw [hCube v hvR,Complex.mul_re] at hZ
  norm_num [Complex.div_re,Complex.div_im] at hZ
  have hΦ : (Φ v).re=0 := by linarith
  exact lifted_phase_re_zero_imp_rightStrip hb hσ hy hv hΦ

/-- Height-coordinate version of the genuine graph, completed by the
physical endpoint value a at both tips. -/
def closedZeroCoordinate (a b u h R lam ε X y : ℝ) : ℝ := by
  classical
  exact if y= -b ∨ y=b then a else zeroCoordinate a b u h R lam ε X y

theorem closedZeroCoordinate_tip (a b u h R lam ε X σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
    closedZeroCoordinate a b u h R lam ε X (σ*b)=a := by
  rcases hσ with Rσ|Rσ <;> simp [closedZeroCoordinate,Rσ]

theorem closedZeroCoordinate_eq_interior {a b u h R lam ε X y : ℝ} (hy : y∈Ioo (-b) b) :
    closedZeroCoordinate a b u h R lam ε X y=zeroCoordinate a b u h R lam ε X y := by
  unfold closedZeroCoordinate
  exact if_neg (not_or.mpr ⟨hy.1.ne',hy.2.ne⟩)

theorem closedZeroCoordinate_eq_normalized {C E X : ℝ} (hE : 0≤E) {j : GraphParameter}
    (hj : j∈interiorParameterDomain C E) :
    closedZeroCoordinate (j.1 0) (j.1 1) (j.1 2) (j.1 3) (j.1 4) (j.1 5) (j.1 6) X
      (setHeight j) = centralGraphCoordinate X j := by
  have hb := (saddleParamDomain_inputs hE hj.1).1.b_pos
  exact closedZeroCoordinate_eq_interior
    ⟨by simpa only [mul_neg,mul_one,setHeight] using mul_lt_mul_of_pos_left hj.2.1 hb,
      by simpa only [mul_one,setHeight] using mul_lt_mul_of_pos_left hj.2.2 hb⟩

private theorem endpoint_height_interior {b σ s : ℝ} (hb : 0<b) (hσ : σ=1 ∨ σ= -1)
    (hs : 0<s) (hbs : s≤b) : σ*b-σ*s∈Ioo (-b) b := by
  rcases hσ with E|E <;> rw [E] <;> constructor <;> simp only [one_mul,neg_mul] <;> linarith

/-- Exact gluing on a common closed inward depth collar, including
the tip. The radius is chosen from the forward lifted physical phase,
not from an unverified chart branch. -/
theorem inwardGraph_eq_closedZeroCoordinate
    {a b u h R lam ε σ T mx my V B X r η : ℝ} {γ v w : ℝ→ℂ}
    (d : PhaseData a b u h R lam ε) (hσ : σ=1 ∨ σ= -1) (hmy : 0<my)
    (hV : 0<V) (hr : 0<r) (haX : a<X)
    (hpos : ∀ y∈Icc (-b) b, 0<boundaryRePhase a b u h R lam ε X y)
    (hηb : η≤b) (hηG : η≤my*(T/2)) (hηr : η≤r^2/(2*(1+V/my)))
    (hγ : γ 0=endpointPoint a b σ)
    (G : PhysicalInwardGraphCertificate γ v w (endpointPoint a b σ) σ T mx my V B) :
    let A := endpointPoint a b σ
    let c := 2*(A-(a:ℂ))
    let B₀ := endpointFactor b σ
    let H := endpointH c B₀ (fun ξ => phaseM u h R ε (A+ξ))
    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let Φ := physicalLocalPhase a u h R lam ε A c B₀
    (∀ v∈ball (0:ℂ) r, coverL H κ v^3= -(3/4:ℂ)*Φ v) →
    (∀ s∈Icc 0 (my*(T/2)), chartL H κ (γ (G.index s)-A)= -(G.index s:ℂ)) →
    ∀ s∈Icc 0 η, G.X s=closedZeroCoordinate a b u h R lam ε X (σ*b-σ*s) := by
  intro A c B₀ H κ Φ hCube hChart s hs
  have hAS := G.horizontal_zero
  change G.X 0=a at hAS
  obtain ⟨hAr,hAi,_,_,_⟩ := tip_root_data (a:=a) d.b_pos hσ
  by_cases hs0 : s=0
  · rw [hs0,mul_zero,sub_zero,hAS]
    exact (closedZeroCoordinate_tip a b u h R lam ε X σ hσ).symm
  have hs' : 0<s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have heta := hs.2.trans hηG
  have hsG : s∈Icc 0 (my*(T/2)) := ⟨hs.1,heta⟩
  have h0G : (0:ℝ)∈Icc 0 (my*(T/2)) := ⟨le_rfl,hs.1.trans heta⟩
  let z := γ (G.index s)
  let y := σ*b-σ*s
  have hY : y∈Ioo (-b) b := endpoint_height_interior d.b_pos hσ hs' (hs.2.trans hηb)
  have hZ : z=cartPoint (G.X s) y := by
    have HZ := G.point s hsG
    change z=(G.X s:ℂ)+((A.im-σ*s:ℝ):ℂ)*I at HZ
    rw [hAi] at HZ
    simpa only [cartPoint,y,mul_comm I] using HZ
  have hx : a<G.X s := by simpa only [hAS] using G.horizontal_strictMono h0G hsG hs'
  have ht : 0<G.index s := by
    refine lt_of_le_of_ne (G.index_mem s hsG).1 ?_
    intro E
    have HE : z=A := by unfold z; rw [← E]; exact hγ
    have HER := congrArg Complex.re HE
    rw [hZ,cartPoint_re,hAr] at HER
    linarith only [HER,hx]
  have HX (t : ℝ) (h : t∈Icc (0:ℝ) s) :
      HasDerivAt G.X (G.X₁ t) t ∧ G.X₁ t≤V/my := by
    have Q := G.first t ⟨h.1,h.2.trans heta⟩
    exact ⟨Q.1,Q.2.2.2⟩
  have hcont : ContinuousOn G.X (Icc 0 s) := fun t h => (HX t h).1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ G.X (interior (Icc 0 s)) :=
    fun t h => (HX t (interior_subset h)).1.differentiableAt.differentiableWithinAt
  have hXbound : G.X s-a≤(V/my)*s := by
    have K := (convex_Icc 0 s).image_sub_le_mul_sub_of_deriv_le hcont hdiff (C:=V/my)
      (fun t ht => by rw [(HX t (interior_subset ht)).1.deriv]; exact (HX t (interior_subset ht)).2)
      0 (left_mem_Icc.mpr hs.1) s (right_mem_Icc.mpr hs.1) hs.1
    simpa only [hAS,sub_zero] using K
  have hwA : z-A=((G.X s-a:ℝ):ℂ)+((-σ*s:ℝ):ℂ)*I := by
    rw [hZ]
    apply Complex.ext
    · simp [A,endpointPoint,Complex.mul_re]
    · simp [A,y,endpointPoint,Complex.mul_im]
  have hσabs : |σ|=1 := by rcases hσ with E|E <;> simp [E]
  have hdist : ‖z-A‖<r^2 := by
    have hD : ‖z-A‖≤(1+V/my)*s := by
      rw [hwA]
      apply (norm_add_le ..).trans
      simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      rw [abs_of_pos (sub_pos.mpr hx),abs_neg,hσabs,one_mul,abs_of_pos hs']
      nlinarith only [hXbound]
    have hden : 0<2*(1+V/my) := by positivity
    have hh := (le_div_iff₀ hden).mp (hs.2.trans hηr)
    nlinarith only [hD,hh,sq_pos_of_pos hr]
  have hR := negative_chart_imp_rightStrip d.b_pos hσ hr ht
    (show z.im∈Ioo (-b) b by rw [hZ,cartPoint_im]; exact hY)
    hCube hdist (hChart s hsG)
  rw [hZ] at hR
  rw [closedZeroCoordinate_eq_interior hY]
  exact (zeroCoordinate_eq_iff d haX hY (hpos y ⟨hY.1.le,hY.2.le⟩) hx).mpr hR


private theorem saddleParamDomain_endpoint_eqs {C E : ℝ} (hE : 0≤E)
    {p : PhaseParameterVector} (hp : p∈saddleParamDomain C E) :
    p 6≤E ∧ (1/2:ℝ)≤p 5 ∧ p 5≤4/3 ∧ p 3=p 5*p 4/(2+p 6*p 4) ∧
    p 2=p 4-p 3 ∧ 2/p 4=1+p 6*(Real.log (p 2)+1-C) := by
  let d := (saddleParamDomain_inputs hE hp).1
  have heE : p 6≤E := by simpa [parameterUpper] using hp.1.2 6
  have hll : (1/2:ℝ)≤p 5 := by simpa [parameterLower,one_div] using hp.1.1 5
  have hlu : p 5≤4/3 := by simpa [parameterUpper] using hp.1.2 5
  have hue : endpointUMin C≤p 2 := by simpa [parameterLower] using hp.1.1 2
  have he := hp.2.2.2.2.2
  change (2:ℝ)=p 4*(1+p 6*(Real.log (max (endpointUMin C) (p 2))+1-C)) at he
  rw [max_eq_right hue] at he
  exact ⟨heE,hll,hlu,(eq_div_iff (by positivity [d.eps_nonneg,d.R_pos])).mpr hp.2.2.2.2.1,
    by linarith only [d.R_eq],(div_eq_iff d.R_pos.ne').mpr (by simpa only [mul_comm] using he)⟩

/-- Both true endpoint collars use one parameter-independent depth and
the analytic inverse certificate gives full derivatives of the extension
even at the tip. Bounds are for inward depth; physical height changes
the sign of the first derivative by -σ and leaves the second unchanged. -/
theorem exists_uniform_closedZeroCoordinate_end_collars (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∃ M₁>0, ∃ M₂>0, ∀ {p : PhaseParameterVector} {X σ : ℝ},
      p∈saddleParamDomain C E → RightAnchor C E X → (σ=1 ∨ σ= -1) →
      ∃ (x x₁ x₂ : ℝ→ℝ),
        (∀ s∈Icc 0 η, x s=closedZeroCoordinate
          (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X (σ*(p 1)-σ*s) ∧
          HasDerivAt x (x₁ s) s ∧ HasDerivAt x₁ (x₂ s) s ∧
          0<x₁ s ∧ x₁ s≤M₁ ∧ |x₂ s|≤M₂) ∧
        ContinuousOn x₂ (Icc 0 η) := by
  obtain ⟨rL,hrL,hLift⟩ := physicalEndpointLiftedPhase_uniform (C:=C) hE
  obtain ⟨r,hr,s,hs,dlo,hdlo,dhi,hdhi,K,hK,hInv⟩ := physicalEndpointInverse_uniform (C:=C) hE
  let μ := endpointNegativeRayHorizontalMargin C E
  let T := physicalInwardRadius s dlo dhi K μ
  let my := dhi⁻¹/4
  let V := ((8/9)*dlo)⁻¹
  let B := physicalInwardAccel dlo K
  let η := min (endpointBMin C E) (min (my*(T/2)) (rL^2/(2*(1+V/my))))
  have hμ : 0<μ := endpointNegativeRayHorizontalMargin_pos hE
  have hT : 0<T := by unfold T physicalInwardRadius physicalInwardAccel; positivity
  have hmy : 0<my := by unfold my; positivity
  have hV : 0<V := by unfold V; positivity
  have hB : 0<B := by unfold B physicalInwardAccel; positivity
  have hη : 0<η := lt_min (endpointBMin_pos hE) (lt_min (by positivity) (by positivity))
  let M₁ := V/my
  let M₂ := 2*V*B/my^3
  refine ⟨η,hη,M₁,by unfold M₁; positivity,M₂,by unfold M₂; positivity,?_⟩
  intro p X σ hp hX hσ
  obtain ⟨d,hA,_,_⟩ := saddleParamDomain_inputs hE hp
  obtain ⟨heE,hll,hlu,hHS,hU,hsolve⟩ := saddleParamDomain_endpoint_eqs hE hp
  have haX : p 0<X := by linarith only [hA,hX.1,endpointRMax_pos C]
  let a := p 0
  let b := p 1
  let u := p 2
  let h := p 3
  let R := p 4
  let lam := p 5
  let ε := p 6
  let A := endpointPoint a b σ
  let c := 2*(A-(a:ℂ))
  let B₀ := endpointFactor b σ
  let H := endpointH c B₀ (fun ξ => phaseM u h R ε (A+ξ))
  let κ := (σ:ℂ)*(Real.pi:ℂ)*I
  let L := chartL H κ
  obtain ⟨D⟩ : Nonempty (PhysicalEndpointInverseCertificate A L r s dlo dhi K) :=
    hInv d.a_nonneg d.b_pos.le d.u_pos d.R_pos d.eps_nonneg heE hll hlu hσ
      hHS hU d.a_eq d.b_sq hsolve
  obtain ⟨_,_,_,hx,hy⟩ := physicalEndpointInverseCertificate_inward_uniform (C:=C) (σ:=σ) hE
    d.a_nonneg d.b_pos.le d.u_pos d.R_pos d.eps_nonneg heE hll hlu hσ hHS hU
    d.a_eq d.b_sq hsolve D
  obtain ⟨G,hG⟩ := physicalEndpointInverseCertificate_inward_graph D hs hdlo hdhi hK.le hμ hσ hx hy
  have hCube := (hLift d.a_nonneg d.b_pos.le d.u_pos d.R_pos d.eps_nonneg heE hll hlu hσ
    hHS hU d.a_eq d.b_sq hsolve).2
  have hbl : endpointBMin C E≤b := by
    simpa [b,parameterLower] using hp.1.1 1
  have hηb : η≤b := (min_le_left ..).trans hbl
  have hηG : η≤my*(T/2) := (min_le_right ..).trans (min_le_left ..)
  have hηr : η≤rL^2/(2*(1+V/my)) := (min_le_right ..).trans (min_le_right ..)
  have hEq := inwardGraph_eq_closedZeroCoordinate (X:=X) d hσ hmy hV hrL haX
    (hX.2 p hp) hηb hηG hηr (by simpa only [Complex.ofReal_zero,neg_zero] using D.zero)
    G (fun z hz => (hCube z hz).2.2.2.2) hG
  have hmx : 0<μ*dhi⁻¹/2 := by positivity
  have hsI (t : ℝ) (ht : t∈Icc 0 η) : t∈Icc 0 (my*(T/2)) := ⟨ht.1,ht.2.trans hηG⟩
  refine ⟨G.X,G.X₁,G.X₂,fun t ht => ?_,G.second_cont.mono (fun t ht => hsI t ht)⟩
  have h₁ := G.first t (hsI t ht)
  have h₂ := G.second t (hsI t ht)
  exact ⟨hEq t ht,h₁.1,h₂.1,(div_pos hmx hV).trans_le h₁.2.2.1,h₁.2.2.2,h₂.2⟩


/-- Converting inward depth back to the physical vertical coordinate
changes the sign of the first derivative by -σ and leaves the second
unchanged. This is a full ambient derivative of the collar extension. -/
theorem inward_depth_to_physical_derivatives {b σ s : ℝ} {x x₁ x₂ : ℝ→ℝ}
    (hσ : σ=1 ∨ σ= -1) (hx : HasDerivAt x (x₁ s) s) (hxx : HasDerivAt x₁ (x₂ s) s) :
    HasDerivAt (fun y => x (b-σ*y)) (-σ*x₁ s) (σ*b-σ*s) ∧
    HasDerivAt (fun y => -σ*x₁ (b-σ*y)) (x₂ s) (σ*b-σ*s) := by
  let y := σ*b-σ*s
  have E : b-σ*y=s := by
    rcases hσ with h|h <;> simp only [y,h] <;> ring
  have Hd : HasDerivAt (fun z : ℝ => b-σ*z) (-σ) y := by
    simpa only [mul_one,id_eq] using (((hasDerivAt_id y).const_mul σ).const_sub b)
  have Hx := hx
  have Hxx := hxx
  rw [← E] at Hx Hxx
  have H₁ := Hx.comp y Hd
  have H₂ := (Hxx.comp y Hd).const_mul (-σ)
  rw [E] at H₁ H₂
  refine ⟨?_,?_⟩
  · simpa only [mul_comm (x₁ s) (-σ),Function.comp_def] using H₁
  · have H : -σ*(x₂ s*(-σ))=x₂ s := by rcases hσ with h|h <;> rw [h] <;> ring
    rw [H] at H₂
    exact H₂


end
end Nuttall.DeficitI.RightStripGlobalGraphEnds

#print axioms Nuttall.DeficitI.RightStripGlobalGraphEnds.lifted_phase_re_zero_imp_rightStrip
#print axioms Nuttall.DeficitI.RightStripGlobalGraphEnds.negative_chart_imp_rightStrip

#print axioms Nuttall.DeficitI.RightStripGlobalGraphEnds.inwardGraph_eq_closedZeroCoordinate

#print axioms Nuttall.DeficitI.RightStripGlobalGraphEnds.exists_uniform_closedZeroCoordinate_end_collars

#print axioms Nuttall.DeficitI.RightStripGlobalGraphEnds.inward_depth_to_physical_derivatives
