import Nuttall.DeficitIIFirstModeEndpointModelImageAnalyticGuards
import Nuttall.DeficitIIFirstModeEndpointModelBandClearance
import Nuttall.DeficitIIFirstModeExteriorAnalytic

namespace Nuttall.DeficitII
open Complex Set Metric MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound
open LensActualEndpointSupport
noncomputable section
set_option autoImplicit false

/-- Both raw angular branches are analytic on the entire closed model
image at the physical band stop, including its endpoint heights. -/
theorem firstMode_endpoint_closed_model_both_raw_analytic
    {Q : Scales} {A w : ℂ} {Lc F F₁ F₂ : ℂ → ℂ}
    {dlo dhi : ℝ} (tip : Bool) (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ (if tip then 1 else -1))
    {a b u h R lam d ε ρ M Xr L η B K rExit rEnd : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t ∈ Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (side : Bool)
    (hρ : ρ ∈ Ioc 0 (min Q.ρmax (Q.my*(Q.S-Q.t₁)/(8*Q.V*(Q.C₁+1))))) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hExit₀ : 0 < rExit)
    (hExit : rExit ≤ Q.C₁*ρ) (hEnd : rEnd ∈ Icc Q.lower Q.upper)
    (hTube : Q.V*(2*Q.C₁) < M)
    (hA : A = cartPoint a (if tip then b else -b)) (hb : 0 < b) (hDepth : Q.V*Q.S ≤ b)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hw : w ∈ D.Z '' modelSupport ρ Q.c₁ Q.C₁ rExit rEnd side)
    {q p : ℕ} (c : Fin p → ℂ) (ell : ℂ)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (tag : Option Bool) (k : Fin 2) :
    AnalyticAt ℂ (fun z =>
      (firstModeLipRawRow q p a b u h R lam d ε χ c ell tag z).ofLp k) w := by
  have CC : Chart Q (cartPoint a (if tip then b else -b)) F F₁ F₂ D.Z D.Z₁
      (if tip then 1 else -1) := by rw [←hA]; exact C
  have hC := firstMode_endpoint_model_disjoint_at_band_stop Q tip side
    CC hAxis hρ hSmall hExit₀ hExit hEnd
  have hOffCut : w ∉ curvedCut b χ := fun hk => Set.disjoint_left.mp hC hw hk
  have hr : rEnd < Q.S := by
    have hh := hEnd.2
    unfold Scales.upper at hh
    linarith only [hh,Q.t₁_lt_S]
  have htr := (Q.transition_radius ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩).trans hEnd.1
  obtain ⟨hoff,hLog⟩ := firstMode_endpoint_model_image_analytic_guards
    D C HS hAxis side hρ.1 hSmall hExit₀ hExit htr hr.le hTube
    (by cases tip <;> simpa using hA) hb hDepth hEnds hw hOffCut
  have hIm : w.im ≠ 0 := by
    obtain ⟨l,hl,rfl⟩ := hw
    have hc : 0 < Q.C₁ := by linarith only [Q.c₁_pos,hSmall]
    have hn := (modelSupport_slit_radius side hρ.1 Q.c₁_pos hc hSmall
      hExit₀ hExit htr l hl).2.2
    have hball : l ∈ closedBall (0:ℂ) Q.S := by simpa only [mem_closedBall,dist_zero_right] using hn.trans hr.le
    have hS : 0 ≤ Q.S := (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le
    have hh := C.distortion 0 (mem_closedBall_self hS) l hball
    rw [C.zero,sub_zero] at hh
    have hd' : |((D.Z l)-A).im| < b :=
      (Complex.abs_im_le_norm _).trans_lt (hh.trans_lt
        ((mul_lt_mul_of_pos_left (hn.trans_lt hr) Q.V_pos).trans_le hDepth))
    intro he
    rw [Complex.sub_im,he,hA,cartPoint_im,zero_sub,abs_neg] at hd'
    cases tip <;> simp [abs_of_pos hb] at hd'
  exact firstModeLipRawRow_analyticAt_signed
    (q:=q) (h:=h) (R:=R) (lam:=lam) (ε:=ε) HS hd hu c ell tag hI hoff hIm (Or.inr hLog) k

end
end Nuttall.DeficitII
