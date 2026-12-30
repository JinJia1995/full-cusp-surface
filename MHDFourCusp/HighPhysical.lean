import MHDFourCusp.HighPhysicalCompare

/-!
# Uniform physical jet comparison on all incoming samples

The constants apply at every point of each incoming cell. They are
chosen before the amplitude, the perturbation and the point. The
reference construction radius is fixed in order to use its regular
Cartesian estimates. No spacing lower bound independent of ε is needed.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Set Topology
open MHD MHD.PressureWord
open MHD.PressureRows (label db)
open Regional
open scoped ContDiff

variable {i : Family} {ρ L B : ℝ}

theorem physical_jet (n : ℕ) (ρ L B r₀ : ℝ) (hr : 0 < r₀) :
    ∃ S ∈ 𝓝[>] (0:ℝ), ∀ {I : Type} (c : I → Sample i ρ L B),
      (∀ k, (c k).ε ∈ S) → (∀ k, (c k).r = r₀) →
      (∀ k, n+4 ≤ (c k).N) → (∀ k, 320+206*n ≤ (c k).q) →
      Cusp.Entry.Jet Cartesian.e none (fun _ => 0) (fun _ => 0)
        (fun k => error n (c k).ε) (n+1) 0 (n+1) (n+1)
        (fun k => actual (c k)) (fun k => plane (c k)) := by
  obtain ⟨M,hM,hbound⟩ := raw_uniform n i ρ L B r₀ hr
  obtain ⟨A,hA,hfirst⟩ := first_uniform i ρ L B
  obtain ⟨d,hd,hdom⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (domain_open.mem_nhds rest_oblique.1)
  have ha := (Sample.tend_actual (i := i) (ρ := ρ) (L := L) (B := B)).eventually
    (Metric.closedBall_mem_nhds _ hd)
  have hp := (Sample.tend_plane (i := i) (ρ := ρ) (L := L) (B := B)).eventually
    (Metric.closedBall_mem_nhds _ hd)
  obtain ⟨W,hW,hw⟩ := ha.and hp
  obtain ⟨S,hS,hs⟩ := ((hbound.and hfirst).and (eventually_mem_set.mpr hW)).exists_mem
  refine ⟨S,hS,?_⟩
  intro I c he hr' hN hq
  have hb (k) := (hs _ (he k)).1.1 (c k) rfl (hr' k)
  have hf (k) := (hs _ (he k)).1.2 (c k) rfl
  have ht (k) := hw (show (c k).ε ∈ W from (hs _ (he k)).2)
  apply augmented_comparison hA.le hb hf hq
  refine all_times hdom ?_ ?_ (spatial_comparison hM.le hb hN)
  · intro k
    simpa only [Sample.G_point] using (ht k).1
  · intro k
    simpa only [Sample.G_point] using (ht k).2

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
