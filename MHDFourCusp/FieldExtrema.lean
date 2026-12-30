import MHDFourCusp.Timing

/-!
# Extremal times of a branch over its two signs and the entire torus
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MHDFourCusp.Cauchy (SurfaceData TorusPeriodic)

variable {T : SurfaceData} {r s δ : ℝ}

def times (T : SurfaceData) (r : ℝ) : Set ℝ :=
  {t | ∃ i : Family, i.branch = r ∧ ∃ y, t = T i y}

/-- Comparing the maximum of an earlier branch with the minimum of a later one. -/
def Earlier (T : SurfaceData) (r s δ : ℝ) : Prop :=
  ∃ a b, IsGreatest (times T r) a ∧ IsLeast (times T s) b ∧ a < b ∧ δ < b-a

theorem extrema (hp : ∀ i, TorusPeriodic (T i)) (hc : ∀ i, Continuous (T i))
    (hr : ∃ i : Family, i.branch = r) :
    (∃ a, IsLeast (times T r) a) ∧ (∃ b, IsGreatest (times T r) b) := by
  classical
  choose lo hi bounds using fun i => (hp i).extremal (hc i)
  let I := Finset.univ.filter fun i : Family => i.branch = r
  have mem (i : Family) : i ∈ I ↔ i.branch = r := by simp [I]
  obtain ⟨j,hj⟩ := hr
  have nonempty : I.Nonempty := ⟨j,(mem j).mpr hj⟩
  obtain ⟨l,hl,low⟩ := I.exists_min_image (fun i => T i (lo i)) nonempty
  obtain ⟨k,hk,high⟩ := I.exists_max_image (fun i => T i (hi i)) nonempty
  refine ⟨⟨_,⟨l,(mem l).mp hl,lo l,rfl⟩,?_⟩,⟨_,⟨k,(mem k).mp hk,hi k,rfl⟩,?_⟩⟩
  · rintro _ ⟨i,hi,y,rfl⟩
    exact (low i ((mem i).mpr hi)).trans (bounds i y).1
  · rintro _ ⟨i,hi,y,rfl⟩
    exact (bounds i y).2.trans (high i ((mem i).mpr hi))

theorem earlier (hp : ∀ i, TorusPeriodic (T i)) (hc : ∀ i, Continuous (T i))
    (hr : ∃ i : Family, i.branch = r) (hs : ∃ i : Family, i.branch = s)
    (hd : 0 < δ)
    (gap : ∀ i j : Family, i.branch = r → j.branch = s → ∀ y z, δ < T j z - T i y) :
    Earlier T r s δ := by
  obtain ⟨a,ha⟩ := (extrema hp hc hr).2
  obtain ⟨b,hb⟩ := (extrema hp hc hs).1
  obtain ⟨i,hi,y,ey⟩ := ha.1
  obtain ⟨j,hj,z,ez⟩ := hb.1
  have lt : δ < b-a := by rw [ey,ez]; exact gap i j hi hj y z
  exact ⟨a,b,ha,hb,sub_pos.mp (hd.trans lt),lt⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.extrema
#print axioms MHDFourCusp.MHD.General.SingleBump.earlier
