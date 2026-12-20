import Physical

/-!
# The constraints of a labelled physical graph

Use the label equation to deduce ℓV = 0. The derivative identities
defining V, W, J and K and the physical equation need only hold locally.
The evolution equations then hold on a neighborhood, as required for
differentiation of the solved normal equation.
-/
namespace Cusp.FromGraph
open Frame Normal
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {s : Symbols ι E}
  {u v : D → Q ι E} {x : D} {Φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {r : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
open Filter

/-- Local identities for the graph and its plane reference. No time
derivative of the stored fields is prescribed. -/
structure ChartData (e : κ → D) (t a : κ) (y : ι → κ) (s : Symbols ι E)
    (u v : D → Q ι E) (Φ : D → ℝ) (l : D →L[ℝ] ℝ) (r : D → E)
    (A : E → E →L[ℝ] E) (U₀ : E) (x : D) : Prop where
  physical : Physical e t a y s u Φ l r A x
  label : ∀ᶠ z in 𝓝 x, s.ℓ ((u z).1 - U₀) = l z
  normalized : ∀ᶠ p in 𝓝 (Symbols.uk (u x)), s.ℓ (s.R p) = 1
  kernel : ∀ᶠ z in 𝓝 x, s.M (Symbols.uk (u z)) (s.R (Symbols.uk (u z))) = 0
  state_a : Chain.mixed e [a] (fun z => (u z).1) =ᶠ[𝓝 x] longitudinal s ∘ u
  state_y : ∀ i, Chain.mixed e [y i] (fun z => (u z).1) =ᶠ[𝓝 x] fun z => (u z).2.2.2 i
  phi_a : Chain.mixed e [a] Φ =ᶠ[𝓝 x] fun z => (u z).2.1.1
  phi_y : ∀ i, Chain.mixed e [y i] Φ =ᶠ[𝓝 x] fun z => (u z).2.1.2 i
  plane : ∀ᶠ z in 𝓝 x, H ι E (v z) = 0 ∧ (G ι E (v z)).2 = 0
  spacing : ∀ i, ∀ᶠ z in 𝓝 x, (G ι E (Chain.mixed e [y i] v z)).1 = 0

namespace ChartData
variable (h : ChartData e t a y s u v Φ l r A U₀ x)
include h

theorem fixed (hu : ContDiff ℝ ∞ u) (hj : (u x).2.1.1 ≠ 0) :
    ∀ᶠ z in 𝓝 x, s.ℓ (u z).2.2.1 = 0 := by
  have he : (s.ℓ ∘ fun z => (u z).1 - U₀) =ᶠ[𝓝 x] l := h.label
  have hk : ContinuousAt (fun z => Symbols.uk (u z)) x :=
    hu.continuous.continuousAt.fst.prodMk hu.continuous.continuousAt.snd.fst.snd
  have hJ := hu.continuous.continuousAt.snd.fst.fst.eventually_ne hj
  filter_upwards [he.eventuallyEq_nhds, h.state_a, hk.eventually h.normalized, hJ]
    with z hz ha hn hne
  have hd := ((contDiff_infty_iff_fderiv.mp hu).1 z).hasFDerivAt.fst
  have eq := ((s.ℓ.hasFDerivAt.comp z (hd.sub_const U₀)).congr_of_eventuallyEq hz.symm).unique
    l.hasFDerivAt
  have hl : s.ℓ (Chain.mixed e [a] (fun w => (u w).1) z) = l (e a) := by
    change s.ℓ (fderiv ℝ (fun w => (u w).1) z (e a)) = _
    rw [hd.fderiv]
    exact DFunLike.congr_fun eq (e a)
  rw [ha, Function.comp_apply, longitudinal, map_add, hn, map_smul, smul_eq_mul,
    h.physical.label, add_eq_left] at hl
  exact (mul_eq_zero.mp hl).resolve_left hne

set_option maxHeartbeats 1400000 in
theorem evolution [DecidableEq ι] (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hΦ : ContDiff ℝ ∞ Φ) (hj : (u x).2.1.1 ≠ 0)
    (hs : ∀ᶠ z in 𝓝 x, s.RegularAt (u z)) :
    ∀ᶠ z in 𝓝 x, Evolution e t a y s u v Φ z := by
  have hk : ContinuousAt (fun z => Symbols.uk (u z)) x :=
    hu.continuous.continuousAt.fst.prodMk hu.continuous.continuousAt.snd.fst.snd
  have hy : ∀ᶠ z in 𝓝 x, ∀ i, Chain.mixed e [y i] (fun w => (u w).1) z = (u z).2.2.2 i :=
    eventually_all.mpr h.state_y
  have hφ : ∀ᶠ z in 𝓝 x, ∀ i, Chain.mixed e [y i] Φ z = (u z).2.1.2 i :=
    eventually_all.mpr h.phi_y
  have hsp := eventually_all.mpr h.spacing
  have hc : ∀ᶠ z in 𝓝 x, Compatible e a y s u v Φ z := by
    filter_upwards [hs, h.plane.eventually_nhds, hsp, h.state_a.eventuallyEq_nhds,
      hy.eventually_nhds, h.phi_a.eventuallyEq_nhds, hφ.eventually_nhds,
      (h.fixed hu hj).eventually_nhds, hk.eventually h.normalized.eventually_nhds]
      with z hz hp h0 ha hyz h1 h2 hf hn
    exact ⟨hz,hu,hv,hΦ,hp,h0,ha,fun i => hyz.mono fun _ hw => hw i,h1,
      fun i => h2.mono fun _ hw => hw i,hf,hn⟩
  have hmap := (graphMap_deriv e a l ((contDiff_infty_iff_fderiv.mp hΦ).1 x)).continuousAt
  filter_upwards [hc, hk.eventually h.physical.matrix.eventually_nhds,
    h.physical.pull.eventuallyEq_nhds, hmap.eventually h.physical.solution.eventually_nhds,
    h.label.eventually_nhds, h.kernel.eventually_nhds] with z hz hm hpu hsol hl hR
  have hp : Physical e t a y s u Φ l r A z :=
    ⟨h.physical.time,h.physical.label,h.physical.transverse,hpu,hsol,hm⟩
  exact hz.physical_evolution hp hl hR

end ChartData
end
end Cusp.FromGraph
