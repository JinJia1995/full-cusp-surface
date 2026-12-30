import MHDFourCusp.TiltedMovingSoftDescent
import MHDFourCusp.TiltedMovingSoftFinish

/-!
# Removing the last weight uniformly on every positive prefix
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
open MaterialShrink (energyUnits normalUnits smooth_on_slice energyUnits_lower normalUnits_upper)
open PressureEnergy (Space)
open MeasureTheory
open TerminalTrace (through)
open Cusp.Cell
open MaterialShrink (afterSobolev sqrt_mass_lower)

variable {p : LayerPlan} {k : Cut} {b : Box} {μ : ℝ → ℝ} {ε s E : ℝ} {n : ℕ}

theorem LayerPlan.high_sobolev (p : LayerPlan) (E : ℝ) (he : 0 < ε) :
    ∃ K ≥ (0:ℝ), ∀ {k : Cut} {b : Box} {μ : ℝ → ℝ} {n : ℕ},
      0 < n → n ≤ p.N → WeightedCell p k b μ ε → AtLevel p k b μ ε n E →
      ∀ s ∈ Icc b.start b.stop, ∀ β : Word, 0 < β.length → β.length+2 ≤ n →
      ∀ z : Cell b, Real.sqrt (μ s) * (lowerScale p.N n (μ b.start) μ s ^ afterSobolev none β *
        ‖energyUnits ε (jet β (state k.q ∘ k.F) (event s z))‖) ≤ K := by
  obtain ⟨C,hC,sob⟩ := Higher.scale_sobolev (F := Q) p.a p.d (Cartesian.spatial 2) Cartesian.e
    none some (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j)
  have hd := p.hwidth
  have hp := p.harea
  refine ⟨C * Real.sqrt E / (Real.sqrt (p.width*p.area)*ε),by positivity,?_⟩
  intro k b μ n hn hN cell level s hs β hβ hl z
  let f := state k.q ∘ k.F
  let L := Cartesian.spatial 2
  let w := lowerScale p.N n (μ b.start) μ s
  have smooth := smooth_on_slice (a := b.lo) (b := b.hi) (L := L) (v := s • Cartesian.e none)
    (f := f) (cell.near s hs)
  have hm := cell.clock.pos s hs
  have ha := Higher.level_mem hn hN
  have wc := Higher.base_clock cell.clock ha
  have hw : 0 < w := wc.pos _ hs
  have mass := Higher.physical_mass (q := k.q) (F := k.F) (ε := ε) b.lo b.hi L
    (s • Cartesian.e none) E n hw.le hm.le (fun x => (cell.min s hs x).1)
    (fun x => (cell.min s hs x).2) (level s hs)
  obtain ⟨parent,width,long,area⟩ := cell.size
  have hw₁ := Hierarchy.clock_le_one wc hs
  have pay := sob b.lo b.hi parent width _ f _ _ _ E n hm hw hw₁
    smooth mass β hβ hl z
  have vol := sqrt_mass_lower (fun i => (width i).le) he.le hd.le hp.le long area
  exact pay.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) vol)

/-- A bound at fixed amplitude. No term depends on the end time or
the smallest spacing attained at that end. -/
theorem LayerPlan.high_drift (p : LayerPlan) (hn : 23 ≤ n) (hN : n ≤ p.N)
    (small : Higher.level p.N n*n ≤ 1/10) (hE : 0 ≤ E) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ρ > (0:ℝ), ∃ B ≥ (0:ℝ),
      ∀ {k : Cut} {b : Box} {μ : ℝ → ℝ}, WeightedCell p k b μ ε → ρ ≤ μ b.start →
        (∀ s ∈ Icc b.start b.stop, k.UncutMass b ε (μ s) s E) →
      ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, ∀ β : Word, β.length+3 ≤ n →
        ‖jet β (state k.q ∘ k.F) (event s z)-jet β (state k.q ∘ k.F) (event b.start z)‖ ≤ B := by
  obtain ⟨F,_,cost⟩ := p.all_levels hn hN hE
  filter_upwards [cost,Ioo_mem_nhdsGT zero_lt_one] with ε get he
  intro ρ hρ
  obtain ⟨K,hK,sob⟩ := p.high_sobolev F he.1
  let D := 4 * (K/ρ^((2:ℝ)*n))/(p.κ*ε)
  have hD : 0 ≤ D := by
    have := p.hκ
    have := he.1
    unfold D
    positivity
  refine ⟨D/ε,div_nonneg hD he.1.le,?_⟩
  intro k b μ h low mass s hs z β len
  let f := state k.q ∘ k.F
  let L := Cartesian.spatial 2
  have near (u) (hu : u ∈ Icc b.start b.stop) :
      ∃ g : Point → Q, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 (event u z)] f := by
    obtain ⟨g,hg,eq⟩ := smooth_on_slice (a := b.lo) (b := b.hi) (L := L)
      (v := u • Cartesian.e none) (f := f) (h.near u hu)
    exact ⟨g,hg,eq z⟩
  have hn' : 0 < n := by omega
  have high := sob hn' hN h (get h mass)
  have bound := Higher.final_drift Cartesian.e none β (L z.val) f (energyUnits ε)
    hn' hN small len h.clock near hρ low hK (fun u hu => high u hu (β++[none])
      (by simp) (by simp only [List.length_append,List.length_singleton]; omega) z)
    le_rfl hs.1 hs.2
  have unit := Real.rpow_le_one (h.clock.pos _ (left_mem_Icc.mpr b.time)).le h.clock.initial
    (by norm_num : (0:ℝ) ≤ 1/4)
  rw [le_div_iff₀ he.1,mul_comm]
  refine (energyUnits_lower he.1 he.2.le _).trans ?_
  rw [map_sub]
  exact bound.trans (mul_le_of_le_one_right hD unit)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.LayerPlan.high_sobolev
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.LayerPlan.high_drift
