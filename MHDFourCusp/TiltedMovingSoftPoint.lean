import MHDFourCusp.TiltedMovingSoftPrices

/-!
# A uniform pointwise estimate at every reduced order on the original cut
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff
open Higher (base level rate level_mem)

theorem lower_point_family {N n : ℕ} {C : ℝ} (hn : 0 < n) (hN : n+1 ≤ N)
    (w : RowBounds) (M L P c A B K H H₀ ν₀ : ℝ)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (X : Set Point)
    (hU : 1 ≤ w.low) (hH : 0 ≤ H₀)
    (hK : IsCompact w.region) (hΩ : ∀ z ∈ w.region, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols w.e) Top.form w.region M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hX : IsCompact X)
    (cost : Covers w N M L P C) (paid : 384*A*C*metricCost M L ≤ c*ν₀) :
    ∃ E ≥ (0:ℝ), ∀ ψ, Ξ.Mem ψ → (∀ z, D dt ψ z = 0) → (∀ z, D db ψ z = 0) →
    ∀ (k : Cut) (x : Point) (m r ε R Z C₀ v : ℝ),
      k.N = N → k.t = t → k.g = lowerLapse ψ ε → k.ν = ν₀/ε →
      x ∈ X → 1/2 ≤ k.g x → m ≤ 2*H₀*ε^50 → m ≤ r → r ≤ 1 → v ≤ 0 →
      k.Core x m ε M L c P A B K C₀ → k.BackgroundData x ε c M L A P H R Z →
      (k.row w x m ε M L P A).Regular → k.Germs x →
      let u := Higher.base (Higher.level N n) r m
      let p := Higher.base (Higher.level N (n+1)) r m
      (k.restrictOrder (n+1)).LowAt x u ε w.low →
      k.lowerBulk n u v x ≤ E * (Higher.rate (Higher.level N n) r m *
        plainDensity k.q k.F ε (n+1) p x) := by
  obtain ⟨F,O,comp,fee⟩ := cost _ hN
  let a := changeCosts w F O
  obtain ⟨Γ,hΓ,clock⟩ := normal_curl_clock_family t Ξ (n+1) (by omega) hX
  obtain ⟨Y,hY,aux⟩ := auxiliary_family a (n+1) M L P H₀ t Ξ X (by omega)
    hU hH hK hΩ hTest ht hb hy hX
  obtain ⟨Z₀,hZ₀,price⟩ := plain_prices a (n+1) c P A B K H ν₀ Γ
  refine ⟨Z₀+Y,add_nonneg hZ₀ hY,?_⟩
  intro ψ hψ h₀ hb₀ k x m r ε R Z C₀ v len hkt hkg hν hx hg hcap hr hr₁ hv core back reg germs u p low
  let j := k.restrictOrder (n+1)
  have he : 0 < ε := reg.amp
  have he₁ : ε ≤ 1 := reg.amp_le
  have hm : 0 < m := reg.lower
  have len' : n+1 ≤ k.N := len.symm ▸ hN
  have short := restricted_row reg len' comp
  have new := (core.reprice he (Y := C) (by rw [hν,div_mul_cancel₀ _ he.ne']; exact paid)).restrictOrder len'
  have ang : -(1/2:ℝ) ≤ ε*ψ x := by
    rw [hkg] at hg
    change 1/2 ≤ 1+ε*ψ x at hg
    linarith only [hg]
  have hclk : normalClockSize j.t j.g j.N x ≤ Γ := by
    change normalClockSize k.t k.g (n+1) x ≤ Γ
    rw [hkt,hkg]
    exact (clock ψ hψ ε he.le he₁ x hx ang).trans (mul_le_of_le_one_left hΓ he₁)
  have price' : j.plainRowCost a ε c P A B K H Γ + Y*ε^5 ≤ Z₀+Y := by
    rw [price ε he j rfl hν]
    exact add_le_add le_rfl (mul_le_of_le_one_right hY (pow_le_one₀ he.le he₁))
  have lev := level_mem hn (by omega : n ≤ N)
  have pack : j.AuxAt x m u ε Y :=
    aux ψ hψ h₀ hb₀ j x m u ε A rfl hkt hkg hx hg hcap (Higher.lower lev.2 hm hr)
      ((Higher.upper lev.1.le hm hr).trans hr₁) short low
  exact new.from_next (restricted_background back (n+1)) short (restricted_germs germs (n+1))
    hclk hn hN rfl hr hr₁ hv (fee j rfl) price' (add_nonneg hZ₀ hY) low pack

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.lower_point_family
