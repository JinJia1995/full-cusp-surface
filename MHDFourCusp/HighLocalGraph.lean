import MHDFourCusp.HighLocal

/-!
# Comparing pulled derivatives on local graphs

The two physical germs may be based at different positions. We
extend each germ at its own point and use the chain rule on the
extended graphs. The original and extended pullbacks agree on a
neighborhood of the graph point, so all mixed derivatives agree.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Set Filter
open Cusp.Chain Cusp.Entry Cusp.FromGraph
open scoped ContDiff Topology

variable {I D : Type*} {κ E : Type} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {x z : I → D} {δ : I → ℝ}
  {K n : ℕ} {u v : I → D → E}

variable [Fintype κ] {ι : Type} {l : D →L[ℝ] ℝ}
  {φ ψ : I → D → ℝ} {b : Normal.Symbols ι E}

omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ D] in
private theorem graph_germ {F f : D → ℝ} {p : D} (h : F =ᶠ[𝓝 p] f) :
    graphMap e a l F =ᶠ[𝓝 p] graphMap e a l f := by
  filter_upwards [h] with w hw
  simp only [graphMap,hw]

omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ D] in
private theorem comp_germ {F f : D → ℝ} {p : D}
    {Y : Type} {G g : D → Y} (hf : ContDiffAt ℝ ∞ f p)
    (h : F =ᶠ[𝓝 p] f) (k : G =ᶠ[𝓝 (graphMap e a l f p)] g) :
    G ∘ graphMap e a l F =ᶠ[𝓝 p] g ∘ graphMap e a l f :=
  ((graph_germ h).fun_comp G).trans
    (k.comp_tendsto (graphMap_deriv e a l (hf.differentiableAt (by simp))).continuousAt)

omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ D] in
private theorem on_graph_germ {U : I → D → E} {Φ : I → D → ℝ} {p : D} {i : I}
    (hf : ContDiffAt ℝ ∞ (φ i) p) (h : Φ i =ᶠ[𝓝 p] φ i)
    (k : U i =ᶠ[𝓝 (graphMap e a l (φ i) p)] u i) :
    onGraph e a l Φ U i =ᶠ[𝓝 p] onGraph e a l φ u i := by
  apply comp_germ hf h
  filter_upwards [k,k.fderiv (𝕜 := ℝ)] with w hw hd
  simp only [physicalJet,directional,hw,hd]

theorem lift_words_local {B : Set (E × (κ → E))}
    (hu : ∀ i, ∀ᶠ w in 𝓝 (graphMap e a l (φ i) (x i)), ContDiffAt ℝ ∞ (u i) w)
    (hv : ∀ i, ∀ᶠ w in 𝓝 (graphMap e a l (ψ i) (x i)), ContDiffAt ℝ ∞ (v i) w)
    (hφ : ∀ i, ∀ᶠ w in 𝓝 (x i), ContDiffAt ℝ ∞ (φ i) w)
    (hψ : ∀ i, ∀ᶠ w in 𝓝 (x i), ContDiffAt ℝ ∞ (ψ i) w)
    (hb : IsCompact B) (here : ∀ i, onGraph e a l φ u i (x i) ∈ B)
    (there : ∀ i, onGraph e a l ψ v i (x i) ∈ B)
    (den : ∀ p ∈ B, b.ℓ (p.2 a) ≠ 0)
    (hp : ∀ i j, directional e j (φ i) =ᶠ[𝓝 (x i)] phiRate a l e b j ∘ onGraph e a l φ u i)
    (hr : ∀ i j, directional e j (ψ i) =ᶠ[𝓝 (x i)] phiRate a l e b j ∘ onGraph e a l ψ v i)
    (hn : n ≤ 2*K+1)
    (h : Jet e t (fun i => graphMap e a l (φ i) (x i)) (fun i => graphMap e a l (ψ i) (x i))
      δ (K+1) 0 (n+1) (n+1) u v) (m : ℕ) (α : List κ) (hα : α.length + m ≤ n+1) :
    Jet e t x x δ (K+1) α.length m m
      (fun i => pulled e a l (φ i) (u i) α) (fun i => pulled e a l (ψ i) (v i) α) := by
  choose U hU h₁ using fun i => smooth_representative (hu i)
  choose V hV h₂ using fun i => smooth_representative (hv i)
  choose Φ hΦ h₃ using fun i => smooth_representative (hφ i)
  choose Ψ hΨ h₄ using fun i => smooth_representative (hψ i)
  have g₁ (i) := on_graph_germ (hφ i).self_of_nhds (h₃ i) (h₁ i)
  have g₂ (i) := on_graph_germ (hψ i).self_of_nhds (h₄ i) (h₂ i)
  have h' := h.congr (fun i => (h₁ i).symm) (fun i => (h₂ i).symm)
  have he₁ : (fun i => graphMap e a l (Φ i) (x i)) =
      (fun i => graphMap e a l (φ i) (x i)) :=
    funext fun i => (graph_germ (e := e) (a := a) (l := l) (h₃ i)).eq_of_nhds
  have he₂ : (fun i => graphMap e a l (Ψ i) (x i)) =
      (fun i => graphMap e a l (ψ i) (x i)) :=
    funext fun i => (graph_germ (e := e) (a := a) (l := l) (h₄ i)).eq_of_nhds
  rw [← he₁,← he₂] at h'
  have hs := lift_words hU hV hΦ hΨ hb
    (fun i => (g₁ i).eq_of_nhds.symm ▸ here i)
    (fun i => (g₂ i).eq_of_nhds.symm ▸ there i) den
    (fun i j => (Germ.mixed_eventuallyEq e [j] (h₃ i)).trans
      ((hp i j).trans ((g₁ i).symm.fun_comp (phiRate a l e b j))))
    (fun i j => (Germ.mixed_eventuallyEq e [j] (h₄ i)).trans
      ((hr i j).trans ((g₂ i).symm.fun_comp (phiRate a l e b j)))) hn h' m α hα
  exact hs.congr
    (fun i => comp_germ (hφ i).self_of_nhds (h₃ i) (Germ.mixed_eventuallyEq e α (h₁ i)))
    (fun i => comp_germ (hψ i).self_of_nhds (h₄ i) (Germ.mixed_eventuallyEq e α (h₂ i)))

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
