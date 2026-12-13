import Nuttall.DeficitIICentralGeometrySlope
import Nuttall.DeficitIICentralEndpointMargin
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Filter
open scoped Topology

noncomputable section

/-- Both geometric endpoint margins on the
same physical D18 interval.

The analytic germ is exactly the one supplied
by D28. No amplitude-zero assumption. -/
theorem d29_physical_endpoint_brackets
    (t₀ B : ℝ)
    (hB : 0 < B) :
    ∃ a : ℝ × ℝ → ℝ,
      AnalyticAt ℝ a (0,1) ∧

      ∀ᶠ q : ℕ in atTop,
        ∀ (hq : 0 < q) (lam : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |lam-(1+e₀*tempoA16CentralU e₀)| ≤
          10/(q:ℝ) →

        let l := d18Left B e₀

        0 < l ∧ l < e₀ ∧

        ContinuousOn (fun e => a (e,lam))
          (Icc l e₀) ∧

        |a (e₀,lam)| ≤ B^2*e₀^3/6 ∧

        a (l,lam) ≤ -2*B^2*e₀^3 ∧

        (∀ e ∈ Icc l e₀,
          Nonempty (TempoA16Saddle e lam) ∧
          ∀ S : TempoA16Saddle e lam,
            S.a = a (e,lam)) ∧

        (∀ (SL : TempoA16Saddle l lam)
           (SR : TempoA16Saddle e₀ lam),
          |SR.a| ≤ B^2*e₀^3/6 ∧
          SL.a ≤ -2*B^2*e₀^3) := by

  obtain ⟨a,ha,_,_,h28⟩ :=
    d28_physical_geometry_slope t₀ B hB

  refine ⟨a,ha,?_⟩

  filter_upwards [
    h28,
    eventually_d27_right_endpoint_margin
      t₀ B hB]
    with q H28 H27

  intro hq lam e₀ hnear l

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  obtain ⟨hlpos,hlt,hcont,hAll⟩ :=
    H28 hq lam hnear

  have hrMem : e₀ ∈ Icc l e₀ :=
    ⟨hlt.le,le_rfl⟩

  have hlMem : l ∈ Icc l e₀ :=
    ⟨le_rfl,hlt.le⟩

  -- D27, transferred to the same analytic germ.

  have hR :
      |a (e₀,lam)| ≤ B^2*e₀^3/6 := by

    obtain ⟨SR⟩ := (hAll e₀ hrMem).1

    have hid :=
      (hAll e₀ hrMem).2.2.2 SR

    rw [← hid]

    calc
      _ ≤ (B^2/6)*e₀^3 :=
        H27 hq lam hnear SR
      _ = _ := by ring

  -- The existing D18 mean-value argument,
  -- with the actual physical derivative D28.

  have hL :
      a (l,lam) ≤ -2*B^2*e₀^3 := by

    exact d18_left_geometry
      (fun e => a (e,lam))
      (fun e => fderiv ℝ a (e,lam) (1,0))
      hB he₀ hR hcont
      (fun e he =>
        (hAll e ⟨he.1.le,he.2.le⟩).2.1)
      (fun e he =>
        (hAll e ⟨he.1.le,he.2.le⟩).2.2.1)

  refine ⟨hlpos,hlt,hcont,hR,hL,?_,?_⟩

  · intro e he
    exact ⟨(hAll e he).1,
      (hAll e he).2.2.2⟩

  · intro SL SR

    have hidL :=
      (hAll l hlMem).2.2.2 SL

    have hidR :=
      (hAll e₀ hrMem).2.2.2 SR

    rw [hidL,hidR]

    exact ⟨hR,hL⟩

end
end Nuttall.DeficitII
