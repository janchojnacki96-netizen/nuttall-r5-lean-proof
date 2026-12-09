import Nuttall.LimitTwoMellinWindows
import Nuttall.LimitTwoMellinCurvature

/-! Neighbor comparison from exact spacing and local curvature. -/
namespace Nuttall.LimitTwo

open Set Filter Metric
open scoped Topology

private theorem mellin_max_of_stationary_concave_deriv {F : ℝ → ℝ} {l u c : ℝ}
    (hc : c∈Ioo l u) (hz : deriv F c=0)
    (h₁ : ∀ s∈Ioo l u, DifferentiableAt ℝ F s)
    (h₂ : ∀ s∈Ioo l u, DifferentiableAt ℝ (deriv F) s)
    (hm : ∀ s∈Ioo l u, deriv (deriv F) s≤0) :
    ∀ x∈Ioo l u, F x≤F c := by
  let A := Ioo l u
  have HA : AntitoneOn (deriv F) A := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo ..)
    · exact fun x hx => (h₂ x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (h₂ x (interior_subset hx)).differentiableWithinAt
    · exact fun x hx => hm x (interior_subset hx)
  have H {a b : ℝ} (ha : a∈A) (hb : b∈A) (hab : a<b) :
      ∃ v∈Ioo a b, deriv F v=(F b-F a)/(b-a) := by
    have hS : Icc a b⊆A := fun x hx => ⟨ha.1.trans_le hx.1,hx.2.trans_lt hb.2⟩
    exact exists_deriv_eq_slope F hab (fun x hx => (h₁ x (hS hx)).continuousAt.continuousWithinAt)
      (fun x hx => (h₁ x (hS (Ioo_subset_Icc_self hx))).differentiableWithinAt)
  intro x hx
  rcases lt_trichotomy x c with h|rfl|h
  · obtain ⟨v,hv,Hv⟩ := H hx hc h
    have HV := HA (show v∈A from ⟨hx.1.trans hv.1,hv.2.trans hc.2⟩) hc hv.2.le
    rw [hz,Hv] at HV
    linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp HV]
  · rfl
  · obtain ⟨v,hv,Hv⟩ := H hc hx h
    have HV := HA hc (show v∈A from ⟨hc.1.trans hv.1,hv.2.trans hx.2⟩) hv.1.le
    rw [hz,Hv] at HV
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp HV]

/-- Quadratic Taylor bounds around the actual stationary position. -/
theorem mellin_envelope_quadratic_bounds {H : ℝ → ℝ} {l u c A B : ℝ}
    (hc : c∈Ioo l u) (hzero : deriv H c=0)
    (h₁ : ∀ s∈Ioo l u, DifferentiableAt ℝ H s)
    (h₂ : ∀ s∈Ioo l u, ∃ d : ℝ, HasDerivAt (deriv H) d s ∧ -B≤d ∧ d≤-A) :
    ∀ x∈Ioo l u, H c-B*(x-c)^2/2≤H x ∧ H x≤H c-A*(x-c)^2/2 := by
  have Hq (D s : ℝ) : HasDerivAt (fun x => D*(x-c)^2/2) (D*(s-c)) s := by
    convert ((((hasDerivAt_id s).sub_const c).pow 2).const_mul D).div_const 2 using 1
    · funext x; simp only [Pi.pow_apply,id_eq,Pi.sub_apply]
    · simp only [id_eq]; ring
  have step (D k : ℝ) (hD : ∀ s∈Ioo l u, k*(deriv (deriv H) s+D)≤0) :
      ∀ x∈Ioo l u, k*(H x+D*(x-c)^2/2)≤k*H c := by
    let F (x : ℝ) := k*(H x+D*(x-c)^2/2)
    have F' (s : ℝ) (hs : s∈Ioo l u) : HasDerivAt F (k*(deriv H s+D*(s-c))) s :=
      ((h₁ s hs).hasDerivAt.add (Hq D s)).const_mul k
    have F'' (s : ℝ) (hs : s∈Ioo l u) : HasDerivAt (deriv F) (k*(deriv (deriv H) s+D)) s := by
      have H₀ := ((h₂ s hs).choose_spec.1.differentiableAt.hasDerivAt.add
        ((hasDerivAt_id s).sub_const c |>.const_mul D)).const_mul k
      simp only [mul_one] at H₀
      apply H₀.congr_of_eventuallyEq
      filter_upwards [(isOpen_Ioo.mem_nhds hs)] with v hv
      exact (F' v hv).deriv
    have Fz : deriv F c=0 := by rw [(F' c hc).deriv,hzero,sub_self,mul_zero,add_zero,mul_zero]
    have Hmax := mellin_max_of_stationary_concave_deriv hc Fz
      (fun s hs => (F' s hs).differentiableAt)
      (fun s hs => (F'' s hs).differentiableAt)
      (fun s hs => (F'' s hs).deriv ▸ hD s hs)
    intro x hx
    have HH := Hmax x hx
    unfold F at HH
    simpa only [sub_self,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,zero_div,add_zero] using HH
  have HA := step A 1 (fun s hs => by
    obtain ⟨d,hd,_,hA⟩ := h₂ s hs
    rw [hd.deriv]
    linarith only [hA])
  have HB := step B (-1) (fun s hs => by
    obtain ⟨d,hd,hB,_⟩ := h₂ s hs
    rw [hd.deriv]
    linarith only [hB])
  intro x hx
  exact ⟨by linarith only [HB x hx],by linarith only [HA x hx]⟩

private theorem abs_log_ratio_lower {v : ℝ} (hv : 0<v) (hvU : v≤4/3) :
    (3/2:ℝ)*|v-1| ≤ |2*Real.log v| := by
  rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  rcases le_total v 1 with h|h
  · have H := Real.log_le_sub_one_of_pos hv
    have HL : Real.log v≤0 := Real.log_nonpos hv.le h
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos HL]
    linarith only [H,h]
  · have H := Real.one_sub_inv_le_log_of_pos hv
    have HL : 0≤Real.log v := Real.log_nonneg h
    have E : 1-v⁻¹=(v-1)/v := by field_simp
    rw [E] at H
    have HH : (3/4:ℝ)*(v-1)≤(v-1)/v := by
      apply (le_div_iff₀ hv).mpr
      calc
        _ = ((3/4:ℝ)*v)*(v-1) := by ring
        _ ≤ 1*(v-1) := mul_le_mul_of_nonneg_right (by linarith only [hvU]) (sub_nonneg.mpr h)
        _ = _ := one_mul _
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg HL]
    linarith only [H,HH]

/-- The relative penalty (12.1), under two-sided local curvature. -/
theorem mellin_neighbor_envelope_penalty {H : ℝ → ℝ} {a m n : ℕ} {t c l u A B : ℝ}
    (ha : 0<a) (hm : 0<m) (hn : 0<n) (hmn : m≠n)
    (hRatio : (m:ℝ)/(n:ℝ)≤4/3) (hA : 0<A) (hBA : B≤2*A)
    (hC : c∈Ioo l u) (hZ : deriv H c=0)
    (h₁ : ∀ s∈Ioo l u, DifferentiableAt ℝ H s)
    (h₂ : ∀ s∈Ioo l u, ∃ d : ℝ, HasDerivAt (deriv H) d s ∧ -B≤d ∧ d≤-A)
    (hN : mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t∈Ioo l u)
    (hM : mellinModePhaseCoordinate a ((m:ℝ)^2*Real.pi) t∈Ioo l u)
    (hWindow : |mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t-c|≤1/(2*(n:ℝ))) :
    H (mellinModePhaseCoordinate a ((m:ℝ)^2*Real.pi) t) -
      H (mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t)
        ≤ -(A/4)*(((m:ℝ)-(n:ℝ))/(n:ℝ))^2 := by
  let Xn := mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t
  let Xm := mellinModePhaseCoordinate a ((m:ℝ)^2*Real.pi) t
  let D := |((m:ℝ)-(n:ℝ))/(n:ℝ)|
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hMN : (1:ℝ)≤|(m:ℝ)-(n:ℝ)| := by
    rcases lt_or_gt_of_ne hmn with h|h
    · have HK : (m:ℝ)+1≤n := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonpos (by linarith only [HK])]
      linarith only [HK]
    · have HK : (n:ℝ)+1≤m := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonneg (by linarith only [HK])]
      linarith only [HK]
  have hD₀ : 0≤D := abs_nonneg _
  have hD : 1/(n:ℝ)≤D := by unfold D; rw [abs_div,abs_of_pos hnR]; gcongr
  have HDiff : (3/2:ℝ)*D≤|Xm-Xn| := by
    have H := abs_log_ratio_lower (div_pos hmR hnR) hRatio
    change _≤|mellinModePhaseCoordinate a ((m:ℝ)^2*Real.pi) t-
      mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t|
    rw [mellinModePhaseCoordinate_sub_mode ha hm hn]
    convert H using 2
    unfold D
    congr 1
    field_simp
  have hDn : |Xn-c|≤D/2 := by
    have H : (1:ℝ)/(2*(n:ℝ))=(1/(n:ℝ))/2 := by ring
    rw [H] at hWindow
    exact hWindow.trans (by linarith only [hD])
  have hDm : D≤|Xm-c| := by
    have H : |Xm-Xn|≤|Xm-c|+|Xn-c| := by
      have HH := abs_add_le (Xm-c) (c-Xn)
      rwa [show Xm-c+(c-Xn)=Xm-Xn by ring,abs_sub_comm c Xn] at HH
    linarith only [HDiff,hDn,H]
  have HH := mellin_envelope_quadratic_bounds hC hZ h₁ h₂
  have H₁ := (HH Xm hM).2
  have H₂ := (HH Xn hN).1
  have hB : 0≤B := by obtain ⟨d,_,Hd₁,Hd₂⟩ := h₂ c hC; linarith only [Hd₁,Hd₂,hA]
  have HDm : D^2≤(Xm-c)^2 := by
    rw [← sq_abs (Xm-c)]
    exact pow_le_pow_left₀ hD₀ hDm 2
  have HDn : (Xn-c)^2≤D^2/4 := by
    rw [← sq_abs (Xn-c),show D^2/4=(D/2)^2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hDn 2
  have HM' := mul_le_mul_of_nonneg_left HDm hA.le
  have HN' := mul_le_mul_of_nonneg_left HDn hB
  have HB' := mul_le_mul_of_nonneg_right hBA (sq_nonneg D)
  have HD2 : D^2=(((m:ℝ)-(n:ℝ))/(n:ℝ))^2 := sq_abs _
  rw [← HD2]
  change H Xm-H Xn≤-(A/4)*D^2
  linarith only [H₁,H₂,HM',HN',HB']

/-- Genuine §12.1 for pairs of modes inside one sufficiently small
fixed cutoff. Curvature and the tuning of their common maximum are
both supplied by the actual physical saddle analysis. -/
theorem eventually_mellinActual_neighbor_penalty_fixed_of_RR (T ε : ℝ) (hε : 0<ε) :
    ∃ η C : ℝ, 0<η ∧ 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∃ xStar : ℝ → ℝ,
          (∀ s∈Ioc (0:ℝ) T, ∀ t∈Ioc (0:ℝ) T,
            |xStar t-xStar s|≤C/Real.log q*|t-s|) ∧
          ∀ t∈Ioc (0:ℝ) T,
            |xStar t|≤ε ∧ |xStar t|<η ∧
            ∃ w : ℝ → ℂ,
              (∀ x : ℝ, |x|≤η → mellinPerturbedPhaseZ q t x (w x)=0) ∧
              (w (xStar t)).re=0 ∧
              ∀ n m : ℕ, 0<n → 0<m → m≠n →
                let a := criticalWindowRadius q
                let Xn := mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t
                let Xm := mellinModePhaseCoordinate a ((m:ℝ)^2*Real.pi) t
                |Xn|<η → |Xm|<η → |Xn-xStar t|≤1/(2*(n:ℝ)) →
                (mellinPerturbedPhase q t Xm (w Xm)).re -
                  (mellinPerturbedPhase q t Xn (w Xn)).re≤
                    -(3*(1/(1+(Real.pi/2)^2))/4/4)*(((m:ℝ)-(n:ℝ))/(n:ℝ))^2 := by
  obtain ⟨η₀,R,hη₀,hR,HE⟩ := eventually_mellinActualEnvelope_curvature_fixed_of_RR T
  let γ := 1/(1+(Real.pi/2)^2)
  let A := 3*γ/4
  let B := 5*γ/4
  have hγ : 0<γ := by unfold γ; positivity
  have hA : 0<A := by unfold A; positivity
  have hB : B<2*A := by unfold A B; linarith only [hγ]
  let η := min η₀ (Real.log (4/3))
  have hLog : 0<Real.log (4/3:ℝ) := Real.log_pos (by norm_num)
  have hη : 0<η := lt_min hη₀ hLog
  have hη₁ : η≤η₀ := min_le_left ..
  have hη₂ : η≤Real.log (4/3) := min_le_right ..
  let ε₀ := min ε (min (η/2) R)
  have hε₀ : 0<ε₀ := lt_min hε (lt_min (half_pos hη) hR)
  obtain ⟨d,C,hd,hdε₀,hC,HM⟩ := eventually_mellinAxial_moving_center_of_RR T ε₀ hε₀
  refine ⟨η,C,hη,hC,?_⟩
  filter_upwards [HE,HM,eventually_criticalFloor_bounds] with q HEq HMq HF r hr hRR
  obtain ⟨y,xStar,Hcenter,Htime⟩ := HMq r hr hRR
  refine ⟨xStar,fun s hs t ht => (Htime s hs t ht).2,?_⟩
  intro t ht
  obtain ⟨hy,hx,hStationary⟩ := Hcenter t ht
  have hdR : d≤R := hdε₀.trans ((min_le_right ..).trans (min_le_right ..))
  have hxη : |xStar t|<η :=
    (hx.trans ((min_le_right ..).trans (min_le_left ..))).trans_lt (half_lt_self hη)
  obtain ⟨w,HW,Henv⟩ := HEq r hr hRR t ht
  have Haxis := (HW (xStar t) (hxη.le.trans hη₁)).2 (((y t):ℂ)*Complex.I) (by
    rw [mem_closedBall,axial_distance_center]
    exact (abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩).trans hdR) hStationary
  have Hreal : (w (xStar t)).re=0 := by rw [← Haxis]; simp [Complex.mul_re]
  let H (x : ℝ) := (mellinPerturbedPhase q t x (w x)).re
  have Hz : deriv H (xStar t)=0 := by
    rw [(Henv _ (hxη.trans_le hη₁)).1.deriv,Hreal,zero_div]
  refine ⟨hx.trans (min_le_left ..),hxη,w,fun x hx => (HW x (hx.trans hη₁)).1,Hreal,?_⟩
  intro n m hn hm hmn a Xn Xm hN hM hW
  have ha : 0<a := zero_lt_one.trans_le HF.2.2.1
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hRatio : (m:ℝ)/(n:ℝ)≤4/3 := by
    have Hlog := mellinModePhaseCoordinate_sub_mode ha hm hn t
    change Xm-Xn=2*Real.log ((m:ℝ)/(n:ℝ)) at Hlog
    have H : Real.log ((m:ℝ)/(n:ℝ))≤Real.log (4/3) := by
      linarith only [Hlog,(abs_lt.mp hM).2,(abs_lt.mp hN).1,hη₂]
    exact (Real.log_le_log_iff (div_pos hmR hnR) (by norm_num)).mp H
  exact mellin_neighbor_envelope_penalty (H:=H) (l:= -η₀) (u:=η₀)
    ha hm hn hmn hRatio hA hB.le (abs_lt.mp (hxη.trans_le hη₁)) Hz
    (fun s hs => (Henv s (abs_lt.mpr hs)).1.differentiableAt)
    (fun s hs => ⟨_,(Henv s (abs_lt.mpr hs)).2⟩)
    (abs_lt.mp (hN.trans_le hη₁)) (abs_lt.mp (hM.trans_le hη₁)) hW

theorem eventually_mellinActual_neighbor_penalty_of_RR (T ε : ℝ) (hε : 0<ε) :
    ∃ η K C : ℝ, 0<η ∧ 0<K ∧ 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∃ xStar : ℝ → ℝ,
          (∀ s∈Ioc (0:ℝ) T, ∀ t∈Ioc (0:ℝ) T,
            |xStar t-xStar s|≤C/Real.log q*|t-s|) ∧
          ∀ t∈Ioc (0:ℝ) T,
            |xStar t|≤ε ∧ |xStar t|<η ∧
            ∃ w : ℝ → ℂ,
              (∀ x : ℝ, |x|≤η → mellinPerturbedPhaseZ q t x (w x)=0) ∧
              (w (xStar t)).re=0 ∧
              ∀ n m : ℕ, 0<n → 0<m → m≠n →
                let a := criticalWindowRadius q
                let Xn := mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t
                let Xm := mellinModePhaseCoordinate a ((m:ℝ)^2*Real.pi) t
                |Xn|<η → |Xm|<η → |Xn-xStar t|≤1/(2*(n:ℝ)) →
                (mellinPerturbedPhase q t Xm (w Xm)).re -
                  (mellinPerturbedPhase q t Xn (w Xn)).re≤
                    -K*(((m:ℝ)-(n:ℝ))/(n:ℝ))^2 := by
  obtain ⟨η,C,hη,hC,H⟩ := eventually_mellinActual_neighbor_penalty_fixed_of_RR T ε hε
  exact ⟨η,3*(1/(1+(Real.pi/2)^2))/4/4,C,hη,by positivity,hC,H⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellin_neighbor_envelope_penalty

#print axioms Nuttall.LimitTwo.eventually_mellinActual_neighbor_penalty_of_RR
