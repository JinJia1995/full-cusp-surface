import MHDFourCusp.EntranceCellSource

/-!
# The first spacetime derivatives of the pulled back differences

At fixed physical coordinates, interchange a spatial derivative
with the time derivative of the perturbation. The old pressure label
costs at most ε⁻⁵¹ to undo. There remains a factor ε¹⁰⁷ after changing
to the time derivative along the old graph.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db dy HasD)
open MHD.CartesianEnergy (perturbedProblem)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
open MHD.PressureRows (D)
namespace Sample
variable (c : Sample i ρ L B)

local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => incoming i ρ L B
local notation "X" => PlaneEquations.Point
open MHD.Divergence (dx dt)
open MHD.CartesianEnergy (Word spaceJet appendWord)


theorem recover {f : Σ₀ → Divergence.Field} (j : Fin 3)
    (hd : ∀ c, DifferentiableAt ℝ (f c) (c.G c.p))
    (h : Along 𝓕 p (dx j) (scale 158 f)) :
    Uniform 𝓕 (fun c => (c.ε^107)⁻¹ • D (dx j) (f c) (c.G c.p)) := by
  cases j using Fin.cases with
  | zero =>
    apply (reciprocal.smul h.der).congr
    refine Eventually.of_forall fun c => ?_
    have hh := c.pull_D (c.spatial_D 0) (hd c) (c.ε^158)⁻¹
    change (c.ε^51 / c.J c.p) • D _ (fun z => (c.ε^158)⁻¹ • f c (c.G z)) _ = _
    rw [hh.value,if_pos rfl,D,map_smul,smul_smul,smul_smul,
      show c.w.J c.v = c.J c.p by rw [J,proj]]
    congr 1
    field_simp [c.J_pos.ne',c.pos.ne']
    ring
  | succ j =>
    apply (down (n := 107) (by decide) h).der.congr
    refine Eventually.of_forall fun c => ?_
    have he := c.spatial_D j.succ
    rw [if_neg (Fin.succ_ne_zero j)] at he
    exact (c.pull_D he (hd c) _).value

theorem time_pull {f : Σ₀ → Divergence.Field}
    (hd : ∀ c, DifferentiableAt ℝ (f c) (c.G c.p))
    (h : Along 𝓕 p (dx 0) (scale 158 f))
    (ht : Uniform 𝓕 (fun c => (c.ε^107)⁻¹ • D dt (f c) (c.G c.p))) :
    Along 𝓕 p dt (scale 107 f) := by
  have hh := recover 0 hd h
  refine Along.make (ht.add (velocity.smul hh)) ?_ (down (n := 107) (by decide) h).val
  refine Eventually.of_forall fun c => ?_
  apply (c.pull_D c.time_D (hd c) (c.ε^107)⁻¹).change
  simp only [D,map_add,map_smul,smul_add]
  rw [smul_comm]
  rfl

theorem along_u (k : PressureWord.Index) :
    Along 𝓕 p (e k) (scale 107 (perturb (i := i) (ρ := ρ) (L := L) (B := B))) := by
  cases k with
  | some j => exact down (by decide) (along_value j)
  | none =>
    exact time_pull (fun c => c.diff.differentiableAt (by simp))
      (down (by decide) (along_value 0))
      (down (n := 107) (by decide) (along_source 0)).val

theorem along_du (k : PressureWord.Index) (j : Fin 3) :
    Along 𝓕 p (e k) (scale 107 (fun c : Σ₀ => D (dx j) c.perturb)) := by
  cases k with
  | some m => exact down (by decide) (along_gradient j m)
  | none =>
    refine time_pull (fun c => (HasD.mixed (c.diff.of_le (by decide)) db (dx j)).diff)
      (down (by decide) (along_gradient j 0)) ?_
    have hh := recover (i := i) (ρ := ρ) (L := L) (B := B) j
      (fun c => (HasD.mixed (c.diff.of_le (by decide)) db dt).diff) (along_source j)
    exact hh.congr (Eventually.of_forall fun c => congrArg ((c.ε^107)⁻¹ • ·)
      (HasD.commute (c.diff.of_le (by decide)) (dx j) dt))

theorem anchor_component (k : PressureWord.Index) (j : Fin 3) :
    Along 𝓕 p (e k) (fun c : Σ₀ => fun z => (c.ε^106)⁻¹ •
      ((c.J z/c.ε) • D (dx j) c.u.sol (c.G z) - (c.J z/c.ε) • D (dx j) c.d.sol (c.G z))) := by
  apply ((along_spacing _).smul (along_du k j)).congr
  refine Eventually.of_forall fun c => ?_
  filter_upwards [c.time_D.diff.continuousAt.tendsto.eventually (c.perturb_D (dx j))] with z hz
  dsimp only [scale]
  rw [hz,← smul_sub,smul_smul,smul_smul]
  congr 1
  rw [div_eq_mul_inv,← inv_pow,← inv_pow]
  ring

theorem anchor_difference (k : PressureWord.Index) :
    Along 𝓕 p (e k) (fun c : Σ₀ => fun z => (c.ε^106)⁻¹ •
      (c.anchor c.u.sol z - c.anchor c.d.sol z)) := by
  have hh := down (n := 106) (by decide) (along_u (i := i) (ρ := ρ) (L := L) (B := B) k)
  have ht : Along 𝓕 p (e k) (fun c : Σ₀ => fun z j => (c.ε^106)⁻¹ •
      ((c.J z/c.ε) • D (dy j) c.u.sol (c.G z) - (c.J z/c.ε) • D (dy j) c.d.sol (c.G z))) :=
    Along.pi fun j => anchor_component k j.succ
  exact hh.prod ((anchor_component k 0).prod ht)

theorem actual_anchor (k : PressureWord.Index) :
    Along 𝓕 p (e k) (fun c : Σ₀ => c.anchor c.u.sol) := by
  have hv := along_anchor (i := i) (ρ := ρ) (L := L) (B := B) (e k)
  apply (((Along.const (εpow 106)).smul (anchor_difference k)).add hv).congr
  refine Eventually.of_forall fun c => Eventually.of_forall fun z => ?_
  dsimp only
  rw [smul_inv_smul₀ (pow_pos c.pos _).ne',sub_add_cancel]

theorem actual_limit :
    Tendsto (fun c : Σ₀ => c.anchor c.u.sol c.p) 𝓕 (𝓝 (fixedSelection i).axisJet) := by
  have ht := (anchor_difference (i := i) (ρ := ρ) (L := L) (B := B) none).val.vanish
    (tends_pow (n := 106) (by decide))
  have hu := ht.add tend_anchor
  rw [zero_add] at hu
  apply hu.congr'
  refine Eventually.of_forall fun c => ?_
  dsimp only
  rw [smul_inv_smul₀ (pow_pos c.pos _).ne',sub_add_cancel]

theorem read_difference (k : PressureWord.Index) :
    Along 𝓕 p (e k) (fun c : Σ₀ => fun z => (c.ε^106)⁻¹ •
      (readJet i (c.anchor c.u.sol z) - readJet i (c.anchor c.d.sol z))) :=
  Along.map_difference (f := fun c : Σ₀ => c.anchor c.u.sol)
    (g := fun c => c.anchor c.d.sol) (r := fun c => (c.ε^106)⁻¹)
    (anchor_difference k) (actual_anchor k).diff (along_anchor _) actual_limit tend_anchor
      (read_smooth i)

end Sample

end MHDFourCusp.Terminal.EntranceCell
end
