import EntryTransfer
import Localize

/-!
# Recovering time derivatives from local physical solutions

For each point choose a smooth extension of the physical germ.
No uniform lower bound on the extension radius is needed.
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

theorem smooth_representative {f : D → E} {p : D}
    (h : ∀ᶠ w in 𝓝 p, ContDiffAt ℝ ∞ f w) :
    ∃ g : D → E, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 p] f := by
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp h
  obtain ⟨g,hg,he⟩ := Localize.extend (isCompact_singleton (x := p)) ho (singleton_subset_iff.mpr hp)
    (f := f) (fun w hw => (show ContDiffAt ℝ ∞ f w from hU hw).contDiffWithinAt)
  exact ⟨g,hg,he p rfl⟩

variable {ι : Type} [Fintype ι] {y : ι → κ} {b : Normal.Symbols ι E}
  {A : E → E →L[ℝ] E}

omit [DecidableEq κ] [FiniteDimensional ℝ D] [Fintype ι] in
private theorem spatial_germ {f g : D → E} {p : D} (h : f =ᶠ[𝓝 p] g) :
    spatialJet e a y f =ᶠ[𝓝 p] spatialJet e a y g := by
  filter_upwards [h, h.fderiv (𝕜 := ℝ)] with w hw hd
  simp only [spatialJet, directional, hw, hd]

omit [DecidableEq κ] [FiniteDimensional ℝ D] in
private theorem evolution_germ {f g : D → E} {p : D} (h : f =ᶠ[𝓝 p] g)
    (hg : directional e t g =ᶠ[𝓝 p] evolution b A ∘ spatialJet e a y g) :
    directional e t f =ᶠ[𝓝 p] evolution b A ∘ spatialJet e a y f :=
  (Germ.mixed_eventuallyEq e [t] h).trans
    (hg.trans ((spatial_germ h).symm.fun_comp (evolution b A)))

theorem physical_times_local {B : Set (E × E × (ι → E))}
    (hu : ∀ i, ∀ᶠ w in 𝓝 (x i), ContDiffAt ℝ ∞ (u i) w)
    (hv : ∀ i, ∀ᶠ w in 𝓝 (z i), ContDiffAt ℝ ∞ (v i) w)
    (ha : a ≠ t) (hy : ∀ j, y j ≠ t)
    (eq : ∀ i, directional e t (u i) =ᶠ[𝓝 (x i)] evolution b A ∘ spatialJet e a y (u i))
    (ref : ∀ i, directional e t (v i) =ᶠ[𝓝 (z i)] evolution b A ∘ spatialJet e a y (v i))
    (hb : IsCompact B) (here : ∀ i, spatialJet e a y (u i) (x i) ∈ B)
    (there : ∀ i, spatialJet e a y (v i) (z i) ∈ B)
    (hA : ∀ p ∈ B, ContDiffAt ℝ ∞ A p.1)
    (hD : ∀ p ∈ B, ∀ i, ContDiffAt ℝ ∞ (b.D i) p.1)
    (hn : n ≤ 2*K+1) (h : Jet e t x z δ (K+1) 0 (n+1) 0 u v) (m : ℕ) :
    Jet e t x z δ (K+1) 0 (n+1) m u v := by
  choose U hU h₁ using fun i => smooth_representative (hu i)
  choose V hV h₂ using fun i => smooth_representative (hv i)
  have h' := h.congr (fun i => (h₁ i).symm) (fun i => (h₂ i).symm)
  have hu' (i) : spatialJet e a y (U i) (x i) ∈ B := by
    rw [(spatial_germ (e := e) (a := a) (y := y) (h₁ i)).eq_of_nhds]
    exact here i
  have hv' (i) : spatialJet e a y (V i) (z i) ∈ B := by
    rw [(spatial_germ (e := e) (a := a) (y := y) (h₂ i)).eq_of_nhds]
    exact there i
  exact (physical_times hU hV ha hy (fun i => evolution_germ (h₁ i) (eq i))
    (fun i => evolution_germ (h₂ i) (ref i)) hb hu' hv' hA hD hn h' m).congr h₁ h₂

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
