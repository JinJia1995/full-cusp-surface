import MHDFourCusp.TiltedRestart27Patch
import MHDFourCusp.GeneralWallSection

/-!
# Gluing the pressure inverse of a periodic physical development
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter FullBoundary
open PressureRows (Chart db label)
open PressureRows.Chart (atLong)
open PressureEnergy (Box)
open PressureWord.Top (Cell)
open Terminal.EntranceCell (physical physical_germ physical_periodic)
open Terminal.EntranceCell.Compression.Tilted
  (Lapse atlas sectionPoint position Bracket patch_of_pressure)
open scoped ContDiff Topology

variable {B b : Box} {g : Divergence.Point → ℝ}

theorem patch_of_centered_fibres {ε : ℝ} {U : State} {S₀ : Set State} {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem S₀ datum))
    {q : Chart} {f : Divergence.Scalar} {s τ l r W κ c : ℝ}
    {sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi} {hg : Lapse B g}
    (he : 0 < ε) (hstart : 0 < B.start) (hs : 0 ≤ s) (hτ : 0 < τ)
    (hn : ∀ p (h : ℝ), g (p+h • db) = g p)
    (hlo : ∀ j : Fin 2, B.lo j.succ = 0) (hhi : ∀ j : Fin 2, B.hi j.succ = 2*Real.pi)
    (agree : ∀ p ∈ u.dom, q.u p = u.sol p)
    (per : ∀ j : Fin 2, Function.Periodic q.u (B.shift j))
    (old : (atlas q u.dom u.sol c sub hg).Runs f s)
    (bands : ∀ y : FullAtlas.Y 2, (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
      let k := g (event 0 (normalPoint 0 y))
      let t := B.start+s*k
      SectionAt U (position q f) u.sol t y (b.lo 0) (b.hi 0) c l r W κ ε ∧
      (∀ x ∈ Icc (l-ε^20) (r+ε^20), FullAtlas.event t x y ∈ u.dom) ∧
      ∀ h ∈ Ioc 0 τ, ∀ v ∈ Icc (b.lo 0) (b.hi 0),
        let t' := B.start+(s+h)*k
        PressureFibre u.dom u.sol q.e c (l-ε^20) (r+ε^20) (v+c)
          (fun x => FullAtlas.event t' x y) (FullAtlas.event t' v y)) :
    (atlas q u.dom u.sol c sub hg).Patch f s (s+τ) := by
  let y := fun z : Cell b => fun j : Fin 2 => z.val j.succ
  let k := fun z : Cell b => g (event 0 (normalPoint 0 (y z)))
  have hy (z : Cell b) (j : Fin 2) : y z j ∈ Icc 0 (2*Real.pi) := by
    have hz := sub z.property
    rw [← hlo j,← hhi j]
    exact ⟨hz.1 j.succ,hz.2 j.succ⟩
  have hz (z : Cell b) : z.val 0 ∈ Icc (b.lo 0) (b.hi 0) :=
    ⟨z.property.1 0,z.property.2 0⟩
  have germ {p : Divergence.Point} (hi : p ∈ u.dom) (ht : 0 < Cartesian.time 2 p) :
      q.u =ᶠ[𝓝 p] u.sol := Filter.mem_of_superset (u.nhds_of_pos hi ht) (fun t ht => agree t ht)
  have fibre (w : ℝ) (hw : w ∈ Ioc s (s+τ)) (z : Cell b) :
      let p := sectionPoint B g w z
      PressureFibre u.dom u.sol q.e c (l-ε^20) (r+ε^20) (label p+c) (atLong p) p := by
    have inc : w-s ∈ Ioc 0 τ :=
      ⟨sub_pos.mpr hw.1,by linarith only [hw.2]⟩
    have h := (bands (y z) (hy z)).2.2 (w-s) inc _ (hz z)
    dsimp only at h ⊢
    obtain ⟨lab,ray,center⟩ := cut_coordinates B hn w z
    rw [lab,ray,center]
    rwa [add_sub_cancel] at h
  refine patch_of_pressure (L := fun _ => l-ε^20) (R := fun _ => r+ε^20)
    hs (le_add_of_nonneg_right hτ.le) old per (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_
  · intro w hw z
    rcases hw.1.eq_or_lt with eq|lt
    · subst w
      obtain ⟨cut,live,_⟩ := bands (y z) (hy z)
      obtain ⟨lab,ray,_⟩ := cut_coordinates B hn s z
      have hk : 0 < k z := by
        change 0 < g (event 0 (normalPoint 0 (fun j => z.val j.succ)))
        rw [← flat_line hn z]
        exact (hg.size z (sub z.property)).1
      have hδ : 0 < ε^20/4 := by positivity
      have hv : z.val 0+c ∈ Icc (b.lo 0+c) (b.hi 0+c) :=
        ⟨add_le_add (hz z).1 le_rfl,add_le_add (hz z).2 le_rfl⟩
      refine ⟨continuousAt_const,continuousAt_const,?_,?_,?_,?_⟩
      · intro a ha
        rw [ray]
        have hi := live a ha
        have ht : 0 < Cartesian.time 2 (FullAtlas.event (B.start+s*k z) a (y z)) := by
          rw [FullAtlas.time_event]
          exact add_pos_of_pos_of_nonneg hstart (mul_nonneg hs hk.le)
        exact ⟨hi,germ hi ht,
          ((u.smooth _ hi).contDiffAt (world_nhds ht)).continuousAt⟩
      · rw [lab,ray]
        exact (cut.margin.leftRoom.trans_lt (sub_lt_self _ hδ)).trans_le hv.1
      · rw [lab,ray]
        exact hv.2.trans_lt ((lt_add_of_pos_right _ hδ).trans_le cut.margin.rightRoom)
      · rw [lab,ray]
        exact cut.margin.unique (by norm_num) hδ hv
    · have F := fibre w ⟨lt,hw.2⟩ z
      refine ⟨continuousAt_const,continuousAt_const,?_,F.lower,F.upper,F.roots⟩
      intro a ha
      obtain ⟨inside,ht,sm⟩ := F.live a ha
      exact ⟨inside,germ inside ht,sm.continuousAt⟩
  · intro z
    dsimp only
    rw [(cut_coordinates B hn s z).2.2]
    exact (bands (y z) (hy z)).1.roots _ (hz z)
  · intro w hw z p a ha hroot
    obtain ⟨φ,_,sm,eq⟩ := (fibre w hw z).charts a ha hroot
    exact ⟨φ,sm,eq⟩

end MHDFourCusp.MHD.GraphVector.FixedWall
end
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.patch_of_centered_fibres
