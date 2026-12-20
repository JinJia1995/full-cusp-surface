import TerminalFiniteTranslations
import TerminalCoreCoverage
import TerminalExteriorCartesian

namespace Cusp.Cartesian

open Set SimpleWave Strip
open Cusp.TerminalUpgrade
open scoped Topology

/-- A fixed-cell chart and the exterior estimate together locate every first
gradient singularity on the transverse periodic cover. Only finitely many
translated copies of the chart are needed in any bounded neighborhood. -/
theorem reverse_inclusion_periodic
    {n : ℕ} {R : ℝ} (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    {P : ℝ → Icc (lower R) (upper R period) → Space n}
    {P₀ : Icc (lower R) (upper R period) → Space n}
    {J : ℝ → Icc (lower R) (upper R period) → ℝ}
    {J₀ : Icc (lower R) (upper R period) → ℝ} {g : Space n → ℝ}
    {t₀ T p d C : ℝ} (ht : t₀ < T) (hd : 0 < d) (hC : 0 ≤ C)
    (per : ∀ i, Function.Periodic g ((axes hr period hp).period i))
    (contP : Continuous P₀) (contJ : Continuous J₀) (nonneg : ∀ z, 0 ≤ J₀ z)
    (limP : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T-δ) T, ∀ z,
      dist (P t z) (P₀ z) < ε)
    (limJ : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T-δ) T, ∀ z,
      |J t z - J₀ z| < ε)
    (scaled : ∀ t ∈ Ioo t₀ T, ∀ z, J t z * g (P t z) ≤ C)
    (core : ∀ t ∈ Ioo t₀ T, ∀ u : ℝ × Icc (lower R) (upper R period),
      |u.1-p| ≤ 5*d/2 → (axes hr period hp).cylinder t u ∈ range (P t))
    (exterior : ∀ a > 0, ∃ B : ℝ, ∀ x, time n x ∈ Ioo t₀ T →
      |longitudinal n x| ≤ a → 2*d < |longitudinal n x-p| → g x ≤ B)
    {x : Space n} (singular : PhysicalGradientSingular (time n) g T x) :
    ∃ (z : Icc (lower R) (upper R period)) (m : Fin n → ℤ),
      J₀ z = 0 ∧ P₀ z + latticeShift period m = x := by
  classical
  let cell := Icc (lower R) (upper R period)
  letI : CompactSpace cell := isCompact_iff_compactSpace.mp isCompact_Icc
  let M := ‖x‖+1
  obtain ⟨B, hb⟩ := exterior M (by dsimp [M]; positivity)
  obtain ⟨S, hS⟩ := finite_lattice_representatives hr period hp M
  letI : Fintype (↑S : Type) := inferInstance
  let W := cell × (↑S : Type)
  let Q : ℝ → W → Space n := fun t z => P t z.1 + latticeShift period z.2
  let Q₀ : W → Space n := fun z => P₀ z.1 + latticeShift period z.2
  let K : ℝ → W → ℝ := fun t z => J t z.1
  let K₀ : W → ℝ := fun z => J₀ z.1
  have hQ₀ : Continuous Q₀ := (contP.comp continuous_fst).add
    ((continuous_of_discreteTopology (f := fun m : ↑S => latticeShift period m)).comp
      continuous_snd)
  have hK₀ : Continuous K₀ := contJ.comp continuous_fst
  have inside (s : ℝ) (hs : s ∈ Ioo (T-(T-t₀)) T) : s ∈ Ioo t₀ T := by
    simpa only [sub_sub_cancel] using hs
  by_contra! off
  apply not_physicalGradientSingular_off_zero_image (P := Q) (P₀ := Q₀)
    (J := K) (J₀ := K₀) (C := C) (r₀ := 1) (δ₀ := T-t₀) (B := B)
    hC one_pos (sub_pos.mpr ht) hQ₀ hK₀ (fun z => nonneg z.1) ?_ ?_ ?_ ?_ ?_ singular
  · intro ε hε
    obtain ⟨δ,hδ,hnear⟩ := limP ε hε
    exact ⟨δ,hδ,fun t ht z => by
      simpa only [Q,Q₀,dist_add_right] using hnear t ht z.1⟩
  · intro ε hε
    obtain ⟨δ,hδ,hnear⟩ := limJ ε hε
    exact ⟨δ,hδ,fun t ht z => hnear t ht z.1⟩
  · intro t htime z
    simpa only [Q,K,latticeShift_periodic hr hp per z.2 (P t z.1)] using
      scaled t (inside t htime) z.1
  · intro y hy htime hout
    have hyM : ‖y‖ ≤ M := by
      rw [dist_eq_norm] at hy
      have h := norm_sub_norm_le y x
      dsimp [M]
      linarith only [hy,h]
    have coords (i : Index n) : |y i| ≤ M :=
      (show ‖y i‖ ≤ ‖y‖ from norm_le_pi_norm y i).trans hyM
    have far : 5*d/2 < |longitudinal n y-p| := by
      apply lt_of_not_ge
      intro near
      obtain ⟨m,hm,u,hu⟩ := hS y (fun i => coords (some i.succ))
      obtain ⟨z,hz⟩ := core (time n y) (inside _ htime) (longitudinal n y,u) near
      exact hout ⟨(z,⟨m,hm⟩),(congrArg (· + latticeShift period m) hz).trans hu.symm⟩
    exact hb y (inside _ htime) (coords (some 0)) (by linarith only [far,hd])
  · intro z hz
    exact off z.1 z.2 hz

end Cusp.Cartesian

#print axioms Cusp.Cartesian.reverse_inclusion_periodic
