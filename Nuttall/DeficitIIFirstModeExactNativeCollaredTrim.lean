import Nuttall.DeficitIIFirstModeExactNativeTrimSupport

namespace Nuttall.DeficitII
open Set
noncomputable section
set_option autoImplicit false

/-- Restrict the original inverse to a larger interior height trim.
Its corresponding native parameter interval is itself supported, so
signed substitution can use a closed trim strictly inside that interval.
The exact inverse, points and tangent are not changed. -/
theorem native_collared_trim_of_inverse_height
    {l r lo hi α β : ℝ} (f inv : ℝ → ℝ) (S : Set ℝ)
    (hα : lo<α) (hαβ : α≤β) (hβ : β<hi)
    (hMon : StrictMonoOn f (Icc l r) ∨ StrictAntiOn f (Icc l r))
    (hInv : ∀ t∈Ioo lo hi, inv t∈Ioo l r ∧ f (inv t)=t ∧ inv t∈S) :
    ∃ lo' hi' l' r' : ℝ,
      lo<lo' ∧ lo'<α ∧ β<hi' ∧ hi'<hi ∧ l'<r' ∧
      Icc l' r'⊆Ioo l r ∧ Icc l' r'⊆S ∧
      ∀ t∈Ioo lo' hi', inv t∈Ioo l' r' := by
  let a := (lo+α)/2
  let b := (β+hi)/2
  have ha₀ : lo<a := by dsimp [a]; linarith
  have ha₁ : a<α := by dsimp [a]; linarith
  have hb₀ : β<b := by dsimp [b]; linarith
  have hb₁ : b<hi := by dsimp [b]; linarith
  have hab : a<b := ha₁.trans_le (hαβ.trans hb₀.le)
  obtain ⟨ha,hfa,_⟩ := hInv a ⟨ha₀,hab.trans hb₁⟩
  obtain ⟨hb,hfb,_⟩ := hInv b ⟨ha₀.trans hab,hb₁⟩
  have haC := Ioo_subset_Icc_self ha
  have hbC := Ioo_subset_Icc_self hb
  have hn : inv a≠inv b := by
    intro he
    exact hab.ne (hfa.symm.trans ((congrArg f he).trans hfb))
  refine ⟨a,b,min (inv a) (inv b),max (inv a) (inv b),ha₀,ha₁,hb₀,hb₁,?_,?_,?_,?_⟩
  · rcases lt_or_gt_of_ne hn with h|h
    · rwa [min_eq_left h.le,max_eq_right h.le]
    · rwa [min_eq_right h.le,max_eq_left h.le]
  · intro s hs
    exact ⟨(lt_min ha.1 hb.1).trans_le hs.1,hs.2.trans_lt (max_lt ha.2 hb.2)⟩
  · exact native_trim_support_of_inverse_height f inv S ha₀ hab.le hb₁ hMon hInv
  · intro t ht
    obtain ⟨hx,hfx,_⟩ := hInv t ⟨ha₀.trans ht.1,ht.2.trans hb₁⟩
    have hxC := Ioo_subset_Icc_self hx
    rcases hMon with hm|hm
    · have h₁ : inv a< inv t := by
        by_contra! h
        have hle := hm.monotoneOn hxC haC h
        rw [hfx,hfa] at hle
        exact ht.1.not_ge hle
      have h₂ : inv t< inv b := by
        by_contra! h
        have hle := hm.monotoneOn hbC hxC h
        rw [hfb,hfx] at hle
        exact ht.2.not_ge hle
      rw [min_eq_left (h₁.trans h₂).le,max_eq_right (h₁.trans h₂).le]
      exact ⟨h₁,h₂⟩
    · have h₁ : inv b< inv t := by
        by_contra! h
        have hle := hm.antitoneOn hxC hbC h
        rw [hfx,hfb] at hle
        exact ht.2.not_ge hle
      have h₂ : inv t< inv a := by
        by_contra! h
        have hle := hm.antitoneOn haC hxC h
        rw [hfa,hfx] at hle
        exact ht.1.not_ge hle
      rw [min_eq_right (h₁.trans h₂).le,max_eq_left (h₁.trans h₂).le]
      exact ⟨h₁,h₂⟩

end
end Nuttall.DeficitII
