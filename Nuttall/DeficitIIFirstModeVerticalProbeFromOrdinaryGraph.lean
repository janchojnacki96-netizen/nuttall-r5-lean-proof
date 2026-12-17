import Nuttall.DeficitIIFirstModeSquareBandReceipts

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- On a vertical native edge the signed plus displacement is west
and the minus displacement is east. Both ordinary banks then directly
supply the arclength probes on the exact sorted graph. -/
theorem native_vertical_probes_of_ordinary_graph_banks
    {V : Type*} [TopologicalSpace V] {ν : Type*} {l : Filter ν}
    (probe : Bool→ν→ℝ) (hProbe : ∀ t, Tendsto (probe t) l (𝓝[>] (0:ℝ)))
    (H : ℂ→V) (X : ℝ→ℝ) (w tangent : ℂ) (o : ℝ)
    (hAt : w.re=X w.im) (hRe : tangent.re=0)
    (hOr : o*tangent.im=1) (Hp Hm : V)
    (hW : Tendsto H (𝓝[{z : ℂ | z.re<X z.im}] w) (𝓝 Hp))
    (hE : Tendsto H (𝓝[{z : ℂ | X z.im<z.re}] w) (𝓝 Hm)) :
    Tendsto (fun v => H (openedLipPhysicalNormal w tangent o (probe true v))) l (𝓝 Hp) ∧
    Tendsto (fun v => H (openedLipPhysicalNormal w tangent (-o) (probe false v))) l (𝓝 Hm) := by
  have ht : tangent=(tangent.im:ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hRe]
  have ho : (o:ℂ)*(tangent.im:ℂ)=1 := by exact_mod_cast hOr
  have hPlus (t : ℝ) : openedLipPhysicalNormal w tangent o t=w-(t:ℂ) := by
    calc
      _ = w+(t:ℂ)*((o:ℂ)*(tangent.im:ℂ))*(I*I) := by
        unfold openedLipPhysicalNormal
        rw [Complex.ofReal_mul]
        conv_lhs => rw [ht]
        ring
      _ = _ := by rw [ho,Complex.I_mul_I]; ring
  have hMinus (t : ℝ) : openedLipPhysicalNormal w tangent (-o) t=w+(t:ℂ) := by
    have he : openedLipPhysicalNormal w tangent (-o) t=openedLipPhysicalNormal w tangent o (-t) := by
      simp only [openedLipPhysicalNormal,neg_mul,mul_neg]
    rw [he,hPlus,Complex.ofReal_neg,sub_neg_eq_add]
  have hp0 : Tendsto (fun t : ℝ => w-(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 w) := by
    have hp : ContinuousAt (fun t : ℝ => w-(t:ℂ)) (0:ℝ) :=
      continuousAt_const.sub Complex.continuous_ofReal.continuousAt
    simpa only [Complex.ofReal_zero,sub_zero] using hp.tendsto.mono_left nhdsWithin_le_nhds
  have hm0 : Tendsto (fun t : ℝ => w+(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 w) := by
    have hp : ContinuousAt (fun t : ℝ => w+(t:ℂ)) (0:ℝ) :=
      continuousAt_const.add Complex.continuous_ofReal.continuousAt
    simpa only [Complex.ofReal_zero,add_zero] using hp.tendsto.mono_left nhdsWithin_le_nhds
  have hp1 : Tendsto (fun t : ℝ => w-(t:ℂ)) (𝓝[>] (0:ℝ))
      (𝓝[{z : ℂ | z.re<X z.im}] w) := by
    refine le_inf hp0 (Filter.le_principal_iff.mpr ?_)
    change ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), (w-(t:ℂ)).re<X (w-(t:ℂ)).im
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht0
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,←hAt]
    exact sub_lt_self _ ht0
  have hm1 : Tendsto (fun t : ℝ => w+(t:ℂ)) (𝓝[>] (0:ℝ))
      (𝓝[{z : ℂ | X z.im<z.re}] w) := by
    refine le_inf hm0 (Filter.le_principal_iff.mpr ?_)
    change ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), X (w+(t:ℂ)).im<(w+(t:ℂ)).re
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht0
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,←hAt]
    exact lt_add_of_pos_right _ ht0
  exact ⟨by simpa only [Function.comp_def,hPlus] using (hW.comp hp1).comp (hProbe true),
    by simpa only [Function.comp_def,hMinus] using (hE.comp hm1).comp (hProbe false)⟩

end
end Nuttall.DeficitII
