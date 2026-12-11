import Nuttall.DeficitISzegoLocalTubeBound
import Nuttall.DeficitICurvedQuarterRoot

namespace Nuttall.DeficitI
open Complex Filter Set Metric TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound SzegoRegularizedTrace CurvedCauchyDeformation BranchCompatibility VerticalRoot
open scoped Topology
noncomputable section

/-- Literal ordinary Szegő bank limits on the nonconvex physical
tube, using the same HS witness as actual H. The bounded analytic
regularization has a common value on K; only the root changes sign. -/
theorem actual_localTube_szego_K_bank_traces
    {a b Xr L η B G : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ}
    {U V W : Set ℂ} (HS : SzegoLocalTubeData a b Xr L η B G χ χ' g U V W)
    {y : ℝ} (hy : y ∈ Ioo (-b) b) :
    let k := cartPoint (χ y) y
    let T₀ := stripRoot a b k
    let H₀ := szegoH a b χ χ' g k
    let Dp := Complex.exp (g k/2+(-T₀)*H₀)
    let Dm := Complex.exp (g k/2+T₀*H₀)
    Tendsto (szegoFunction a b χ χ' g) (𝓝[CurvedQuarterRoot.betweenCuts a b χ] k) (𝓝 Dp) ∧
    Tendsto (szegoFunction a b χ χ' g) (𝓝[CurvedQuarterRoot.rightPatch a b χ] k) (𝓝 Dm) ∧
    Dp*Dm=Complex.exp (g k) := by
  intro k T₀ H₀ Dp Dm
  have hkK : k ∈ curvedCut b χ := by
    change (cartPoint (χ y) y).im ∈ Icc (-b) b ∧
      (cartPoint (χ y) y).re=χ (cartPoint (χ y) y).im
    rw [cartPoint_im,cartPoint_re]
    exact ⟨Ioo_subset_Icc_self hy,rfl⟩
  have hk := HS.cut_subset hkK
  have hU := HS.tube_open.mem_nhds hk
  have hH := (HS.szegoH_continuousOn k hk).continuousAt hU
  have hg := (HS.analytic k (HS.tube_subset hk)).continuousAt
  obtain ⟨hp,hm⟩ := curvedRoot_strip_traces HS.graph.height_pos hy (HS.graph.graph_value y hy).1
  have hLocal {A : Set ℂ} {T : ℂ}
      (hOff : A ⊆ (curvedCut b χ)ᶜ)
      (hRoot : Tendsto (curvedRoot a b χ) (𝓝[A] k) (𝓝 T)) :
      Tendsto (szegoFunction a b χ χ' g) (𝓝[A] k)
        (𝓝 (Complex.exp (g k/2+T*H₀))) := by
    have hExp := (((hg.tendsto.mono_left (nhdsWithin_le_nhds (s:=A))).div_const 2).add
      (hRoot.mul (hH.tendsto.mono_left (nhdsWithin_le_nhds (s:=A))))).cexp
    apply hExp.congr'
    filter_upwards [(show ∀ᶠ z in 𝓝 k, z∈U from hU).filter_mono
      (nhdsWithin_le_nhds (s:=A)),self_mem_nhdsWithin (a:=k) (s:=A)] with z hzU hzA
    unfold szegoFunction
    rw [HS.szegoExponent_eq hzU (hOff hzA)]
  refine ⟨hLocal (fun z hz hcut => (ne_of_lt hz.2.2) hcut.2) hp,
    hLocal (fun z hz hcut => (ne_of_gt hz.2.2) hcut.2) hm,?_⟩
  dsimp only [Dp,Dm]
  rw [← Complex.exp_add]
  congr 1
  ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_localTube_szego_K_bank_traces
