import Nuttall.DeficitIMellinCompactScalarEnvelope

/-! Exact geometric input to the scalar envelope on either true
endpoint circle. Strict radius excludes all real points; equality
at the limiting radius is not asserted. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.OuterLog

noncomputable section

set_option autoImplicit false

theorem exists_actual_mellin_scalar_caps_on_circle
    {a b u h R lam d ε ρ σ : ℝ} {χ : ℝ→ℝ} (q : ℕ) (ell : ℂ)
    (hu : 0<u) (hd : 0<d)
    (hσ : σ=1 ∨ σ= -1) (hρ : 0<ρ) (hρb : ρ<b)
    (hClear : ∀ w : ℂ, ‖w-cartPoint a (σ*b)‖=ρ → 128≤d*w.re) :
    ∃ Aminus Aplus Bφ : ℝ, ∀ w : ℂ, ‖w-cartPoint a (σ*b)‖=ρ →
      let T := curvedRoot a b χ w
      let G := localG u h R lam ε w (rootSheet a u w T)
      let φ := phaseWithRoot a u h R lam ε w T
      let f := Complex.exp (weightLog d w)
      ‖Complex.exp (-((q:ℂ)*(G-ell/2)))‖≤Aminus ∧
        ‖Complex.exp ((q:ℂ)*(G-ell/2))‖≤Aplus ∧
        ‖f⁻¹*Complex.exp (-((q:ℂ)*φ))‖≤Bφ := by
  have hb : 0<b := hρ.trans hρb
  let K := sphere (cartPoint a (σ*b)) ρ
  have hK : IsCompact K := isCompact_sphere _ _
  have hKphys (w : ℂ) (hw : w∈K) :
      w.im≠0 ∧ w≠cartPoint a b ∧ w≠cartPoint a (-b) ∧ 128≤d*w.re := by
    have hwρ : ‖w-cartPoint a (σ*b)‖=ρ := by
      simpa only [K,mem_sphere,dist_eq_norm] using hw
    have him := Complex.abs_im_le_norm (w-cartPoint a (σ*b))
    rw [Complex.sub_im,cartPoint_im,hwρ] at him
    have hσnorm : |σ*b|=b := by
      rcases hσ with hσ|hσ <;> simp [hσ,abs_of_pos hb]
    have hnr : w.im≠0 := by
      intro h₀
      rw [h₀,zero_sub,abs_neg,hσnorm] at him
      exact hρb.not_ge him
    refine ⟨hnr,?_,?_,hClear w hwρ⟩
    · intro he
      rcases hσ with hσ|hσ
      · rw [he,hσ,one_mul,sub_self,norm_zero] at hwρ
        exact hρ.ne' hwρ.symm
      · rw [he,cartPoint_im,hσ,neg_one_mul,abs_of_nonneg (by linarith only [hb] : 0≤b- -b)] at him
        linarith only [him,hρb,hb]
    · intro he
      rcases hσ with hσ|hσ
      · rw [he,cartPoint_im,hσ,one_mul,abs_of_nonpos (by linarith only [hb] : -b-b≤0)] at him
        linarith only [him,hρb,hb]
      · rw [he,hσ,neg_one_mul,sub_self,norm_zero] at hwρ
        exact hρ.ne' hwρ.symm
  obtain ⟨Am,Ap,Bφ,hh⟩ :=
    exists_actual_mellin_scalar_caps_on_compact (χ:=χ) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      q ell hK hu hb hd hKphys
  refine ⟨Am,Ap,Bφ,?_⟩
  intro w hw
  exact hh w (by simpa only [K,mem_sphere,dist_eq_norm] using hw)

end

#print axioms Nuttall.DeficitI.exists_actual_mellin_scalar_caps_on_circle

end Nuttall.DeficitI
