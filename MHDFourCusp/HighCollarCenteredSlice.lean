import MHDFourCusp.CollarCenteredCutoff
import MHDFourCusp.CollarNormalizedSlice
import MHDFourCusp.HighCollarCentered

/-! The real incoming Cartesian field supplies the germs of the
centered datum, without a global smoothness assumption on the chosen
representative outside the development. -/
set_option autoImplicit false


noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional
open Cusp.FullAtlas Cusp.LocalConstruction
open FullBoundary (Development)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open scoped ContDiff
variable {ε R ρ δ : ℝ} {N q : ℕ} {τ a x : Family → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

theorem actual_slab_point (g : EntranceStrip N q ρ u d w t)
    (hd : 0 < δ) (hw : δ ≤ ρ/4) {s X : ℝ} (hs : s ∈ Times ε τ i)
    (hx : X ∈ Icc (w.Φ (s,-(5*δ/4))) (w.Φ (s,-(δ/4))) ∨
      X ∈ Icc (w.Φ (s,δ/4)) (w.Φ (s,5*δ/4))) (y : Y 2) :
    event s X y ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol (event s X y) := by
  obtain ⟨b,_,hb,he⟩ := slab_representation g hd hw hs hx
  have hb' : |b| ≤ ρ := hb.trans (by linarith only [hw,g.size.1])
  have h := (g.points s hs b hb' y).toCloseAt
  rw [← he]
  exact ⟨h.inside,h.smooth⟩

theorem actual_slab_in_old_roof {D r L F ζ : ℝ} {p₀ P : ℕ} {C : Family → ℝ}
    {T : ℝ → ℝ} (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hd : 0 < δ) (hw : δ ≤ ρ/4)
    {s X : ℝ} (hs : s ∈ Times ε τ i)
    (hx : X ∈ Icc (w.Φ (s,-(5*δ/4))) (w.Φ (s,-(δ/4))) ∨
      X ∈ Icc (w.Φ (s,δ/4)) (w.Φ (s,5*δ/4))) (y : Y 2) :
    event s X y ∈ CartesianEnergy.openRoof (RegularCost.lowered T (ε^50/2)) := by
  obtain ⟨b,_,hb,he⟩ := slab_representation g hd hw hs hx
  have hb' : |b| ≤ ρ := hb.trans (by linarith only [hw,g.size.1])
  obtain ⟨_,hRoof,_⟩ := h.inside h.time w hs g.size.2 hb' y
  rw [← he]
  exact hRoof


open Cusp.FullShear Cusp.Chain
open MHD.CartesianEnergy (spaceJet)
open MHD.PressureWord (jet jet_add jet_linear)
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Strip.Point 2))

theorem normalizedSlice_smooth {f : Divergence.Field} {s c ε : ℝ} {z : Strip.Point 2}
    (hf : ContDiffAt ℝ ∞ f (centerJoin s c z)) :
    ContDiffAt ℝ ∞ (normalizedSlice s c ε f) z := by
  apply (Aug.coords (E := State) (W := ℝ)).symm.contDiff.contDiffAt.comp z
  exact (contDiffAt_const.smul ((hf.comp z (centerJoin_smooth s c).contDiffAt).sub
    contDiffAt_const)).prodMk contDiffAt_const

private theorem const_mixed_bound {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (k : Z) (β : List (Cartesian.Index 2)) (z : Cartesian.Space 2) :
    ‖mixed Cartesian.e β (fun _ => k) z‖ ≤ ‖k‖ := by
  cases β with
  | nil => exact le_rfl
  | cons j β =>
    rw [mixed_cons,show directional Cartesian.e j (fun _ : Cartesian.Space 2 => k) = 0 by
      funext y; simp [Chain.directional]]
    rw [Reg.mixed_zero]
    simp

theorem normalizedSlice_jets {f : Divergence.Field} {s c ε A : ℝ} {z : Strip.Point 2}
    (hu : ContDiffAt ℝ ∞ f (centerJoin s c z)) (he : |ε| ≤ 1)
    (β : List (Fin 3))
    (h : ‖spaceJet (fun j : Fin β.length => β.get j)
      (fun y => ε⁻¹ • (f y - MHD.rest)) (centerJoin s c z)‖ ≤ A) :
    ‖mixed ax β (normalizedSlice s c ε f) z‖ ≤
      ‖Aug.lift (E := State) (W := ℝ)‖ * A + ‖Aug.extra (E := State) (W := ℝ)‖ := by
  let U := fun y => ε⁻¹ • (f y - MHD.rest)
  let L := Aug.lift (E := State) (W := ℝ)
  let Xi := Aug.extra (E := State) (W := ℝ)
  let g := fun y => L (U y) + Xi ε
  let p := centerJoin s c z
  have hu' : ContDiffAt ℝ ∞ U p := contDiffAt_const.smul (hu.sub contDiffAt_const)
  have hL : ContDiffAt ℝ ∞ (fun y => L (U y)) p := L.contDiff.contDiffAt.comp p hu'
  have hg : ContDiffAt ℝ ∞ g p := hL.add contDiffAt_const
  have heq : normalizedSlice s c ε f = g ∘ centerJoin s c :=
    funext fun y => Aug.pair_add (U (centerJoin s c y)) ε
  rw [heq,centerJoin_mixed s c z β hg]
  change ‖jet (β.map some) (fun y => L (U y) + Xi ε) p‖ ≤ _
  rw [jet_add hL contDiffAt_const,jet_linear hu' L]
  have hjet : ‖jet (β.map some) U p‖ ≤ A := by
    simpa [spaceJet,U,p] using h
  have htag : ‖Xi ε‖ ≤ ‖Xi‖ := (Xi.le_opNorm ε).trans
    (by rw [Real.norm_eq_abs]; exact mul_le_of_le_one_right (norm_nonneg _) he)
  exact (norm_add_le _ _).trans (add_le_add
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hjet (norm_nonneg _)))
    ((const_mixed_bound (Xi ε) (β.map some) p).trans htag))

theorem centerJoin_period_shift (s c v : ℝ) (z : Strip.Point 2) (j : Fin 3) :
    centerJoin s c (z+v • ax j) =
      centerJoin s c z + v • Cartesian.e (some j) := by
  unfold centerJoin
  rw [nativeJoin_shift]
  abel

theorem normalizedSlice_period {s c : ℝ} {z : Strip.Point 2}
    (h : centerJoin s c z ∈ u.dom) (j : Fin 2) :
    normalizedSlice s c ε u.sol (z + (2*Real.pi) • ax j.succ) =
      normalizedSlice s c ε u.sol z := by
  unfold normalizedSlice
  rw [centerJoin_period_shift]
  exact congrArg (fun y => Aug.pair (ε⁻¹ • (y-MHD.rest)) ε) (u.shift j _ h)

theorem exterior_centered_germs {ρ L V : ℝ} (δ : ℝ) (hd : 0 < δ) (n : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {D r R F ζ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ}
      {T : ℝ → ℝ} {U : PlaneRays.Profile} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
      {κ M : ℝ},
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d →
      EntranceStrip N q ρ u d w t →
      PlaneGap ε 1 R ρ L U τ a x i w →
      (∃ Z, Regional.Control ε Z V) → L*ε < (fixedSelection i).r →
      260 ≤ q → n+3 ≤ N → δ ≤ ρ/4 →
      (∀ s ∈ interior (Times ε τ i), ∀ l, |l| < ρ/2 → ∀ y : Y 2,
        AtPoint q ρ L κ M u w (event s l y)) →
      ∀ s ∈ interior (Times ε τ i), ∀ l,
        δ/2 ≤ |l| → |l| ≤ δ →
        let c := w.Φ (s,l)
        let v := normalizedSlice s c ε u.sol
        ∀ z : Strip.Point 2, |z 0| ≤ lo i*δ^3/64 →
          ContDiffAt ℝ ∞ v z ∧
          (∀ β : List (Fin 3), β.length ≤ n → ‖mixed ax β v z‖ ≤ K) ∧
          ∀ j : Fin 2, v (z + (2*Real.pi) • ax j.succ) = v z := by
  obtain ⟨A,hA,h⟩ := exterior_slab_from_entrance (i := i) (ρ := ρ) (L := L) (V := V) δ hd n
  refine ⟨‖Aug.lift (E := State) (W := ℝ)‖*A+‖Aug.extra (E := State) (W := ℝ)‖,
    by positivity,?_⟩
  filter_upwards [h,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε hsmall
  intro D r R F ζ N q p₀ P C τ a x T U d ξ u w t κ M hf g hg hV hflat hq hN hw hain s hs l hl hL c v z hz
  have hband := centered_plane_slab hf g hg hd hw (interior_subset hs) hl hL
  have hx := hband (c+z 0) (by
    have hz' := abs_le.mp hz
    change c - _ ≤ c+z 0 ∧ c+z 0 ≤ c + _
    exact ⟨by linarith only [hz'.1],by linarith only [hz'.2]⟩)
  have hp := actual_slab_point g hd hw (interior_subset hs) hx (fun j => z j.succ)
  have hh := hε hf g hg hV hflat hq hN hw hain s hs _ hx (fun j => z j.succ)
  rw [← centerJoin_event s c z] at hp hh
  refine ⟨normalizedSlice_smooth hp.2,?_,fun j => normalizedSlice_period hp.1 j⟩
  intro β hβ
  exact normalizedSlice_jets hp.2 (by rw [abs_of_pos hsmall.1]; exact hsmall.2.le) β
    (hh β.length hβ (fun j => β.get j))

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.actual_slab_point

#print axioms MHDFourCusp.Terminal.EntranceCell.normalizedSlice_jets

#print axioms MHDFourCusp.Terminal.EntranceCell.exterior_centered_germs
