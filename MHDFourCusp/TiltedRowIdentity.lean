import MHDFourCusp.TiltedRowSplit
import MHDFourCusp.TiltedRowNormalize
import MHDFourCusp.EntranceForcing

/-!
# The physical equation of an arbitrary lower word

One coefficient derivative has two cases. A spatial derivative
followed by a time input is reserved for the spacing estimate. All
other singletons, the forcing, and all terms with at least two
coefficient derivatives are combined before applying M. Thus the
formula is valid also for words of length one.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

def remainingTime (α : Word) (A : Point → Grad Q →L[ℝ] Rows)
    (z : Point → Q) (x : Point) : Rows :=
  ∑ i ∈ Finset.univ.erase (none : Index), α.count i • step i A x
    (timeMask (jet (α.erase i) (gradient z) x))

theorem row_singles_decompose (α : Word) (A : Point → Grad Q →L[ℝ] Rows)
    (z : Point → Q) (x : Point) :
    let W := fun i : Index => jet (α.erase i) (gradient z) x
    (∑ i, single α A (gradient z) x i) =
      rowSingles α A z x + ∑ i ∈ Finset.univ.erase (none : Index),
        α.count i • step i A x (timeMask (W i)) := by
  intro W
  let F (i : Index) := α.count i • step i A x (rowSlots i (W i))
  let G (i : Index) := α.count i • step i A x (timeMask (W i))
  let I := Finset.univ.erase (none : Index)
  have h₀ : rowSlots none (W none) = W none := by funext j; simp [rowSlots]
  have hs (i : Index) (hi : i ∈ I) : W i = rowSlots i (W i) + timeMask (W i) := by
    have hin := (Finset.mem_erase.mp hi).1
    funext j
    by_cases hj : j = none
    · subst j
      simp [rowSlots,timeMask,hin]
    · simp [rowSlots,timeMask,Pi.single_apply,hin,hj]
  have hu : ∑ i ∈ I, single α A (gradient z) x i = ∑ i ∈ I, (F i + G i) := by
    apply Finset.sum_congr rfl
    intro i hi
    change α.count i • step i A x (W i) = _
    conv_lhs => rw [hs i hi,map_add,nsmul_add]
  have hf : rowSingles α A z x = F none + ∑ i ∈ I, F i :=
    (Finset.add_sum_erase Finset.univ F (Finset.mem_univ (none : Index))).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (none : Index)),hu,hf,
    Finset.sum_add_distrib,add_assoc]
  have hn : single α A (gradient z) x none = F none := by
    unfold F
    rw [h₀]
    rfl
  rw [hn]

theorem physical_source_eq (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 ∧ D db g y = 0 ∧ g y ≠ 0)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hgs : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let p := F x
    let P := entrancePressureOperator q t d₀ g
    let W := entranceWordColumn q t d₀ g α
    assemble (lowerNativeRows (c q p) (PressureEnergy.Graph.diff W p)) =
      physicalSource q t d₀ g x α - remainingTime α P z x := by
  intro F z p P W
  obtain ⟨hd,ht₀,hb₀,hgn⟩ := hg.self_of_nhds
  have hP := entrance_pressure_operator_smooth q t d₀ g x h hz hgs hgn ha
  have hEq := entrance_forcing_germ q t d₀ g x ht hb hy hg hv
  have hstep := entrance_word_pressure_operator q t d₀ g x α ht hb hy hd ht₀ hb₀ hi hL
  have hj := leibniz hP (gradient_smooth hz) α
  rw [separate,commute_gradient hz α,singletons (gradient_smooth hz),row_singles_decompose] at hj
  have hE := eq_sub_of_add_eq (hj.symm.trans (jet_congr hEq α).self_of_nhds)
  have hmain : assemble (lowerNativeRows (c q p) (PressureEnergy.Graph.diff W p)) =
      P x (gradient (jet α z) x) := by
    change _ = (operator q.e (state q p)) (physicalTiltedArrayCLM (g x)
      (lowerClockSlope t g x) (gradient (jet α z) x))
    rw [physicalTiltedArrayCLM_apply]
    exact hstep
  let U := fun i : Index => jet (α.erase i) (gradient z) x
  let T := ∑ i ∈ Finset.univ.erase (none : Index), α.count i • step i P x (timeMask (U i))
  change P x (gradient (jet α z) x) =
    jet α (forcing q.e ∘ z) x - (rowSingles α P z x + T + terms 2 α P (gradient z) x) at hE
  rw [hmain,hE]
  change _ = jet α (forcing q.e ∘ z) x - terms 2 α P (gradient z) x -
    rowSingles α P z x - T
  abel

def physicalInput (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) : State :=
  lowerSpatialPre (c q (affineClock t d₀ g x)) (physicalSource q t d₀ g x α)

def nativeSpacingWork (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) : ℝ :=
  let F := affineClock t d₀ g
  let z := state q ∘ F
  let p := F x
  let G := PressureEnergy.Solution.graph q cut ν
  let W := entranceWordColumn q t d₀ g α
  let Y := lowerWork G W p (lowerClockSlope t g x)
  let P := entrancePressureOperator q t d₀ g
  Y (g x • (G.c p).M (lowerSpatialPre (G.c p) (remainingTime α P z x)))

theorem native_row_eq (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 ∧ D db g y = 0 ∧ g y ≠ 0)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hgs : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let a := lowerClockSlope t g x
    nativeRow G W p a (g x) =
      lowerWork G W p a ((G.fields.M p) (g x • physicalInput q t d₀ g x α)) -
        nativeSpacingWork q t d₀ g cut ν x α := by
  intro p G W a
  let F := affineClock t d₀ g
  let z := state q ∘ F
  let P := entrancePressureOperator q t d₀ g
  let X := PressureEnergy.Graph.diff W p
  let A := physicalSource q t d₀ g x α
  let B := remainingTime α P z x
  let b := c q p
  let Y := lowerWork G W p a
  have hs : assemble (lowerNativeRows b X) = A - B :=
    physical_source_eq q t d₀ g x α ht hb hy hg hv hi h hz hgs ha hL
  have he : nativeRowInput G W p = lowerSpatialPre b (A - B) := by
    rw [← hs,lowerSpatialPre_apply,extract_assemble]
    rfl
  change Y (g x • b.M (nativeRowInput G W p)) =
    Y (b.M (g x • lowerSpatialPre b A)) - Y (g x • b.M (lowerSpatialPre b B))
  rw [he]
  simp only [map_smul,map_sub,smul_sub]

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.native_row_eq
