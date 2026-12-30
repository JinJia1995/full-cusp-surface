import MHDFourCusp.TiltedCoreTrace
import MHDFourCusp.PressureSmoothPacked
import MHDFourCusp.TiltedVectorGraph

/-! The fixed-cut trace estimates applied to the actual affine MHD clock.
Only the raw physical state is used, not the spacing-weighted
residual variables in the packed pressure data. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace
open Cusp Filter Set
open PressureRows (Chart D HasD db label)
open Divergence (dt)
open scoped ContDiff

def clockMap (a : ℝ) (g : Point → ℝ) (z : Point) : Point :=
  z + (Cartesian.time 2 z * (g z-1)) • dt + a • dt

private theorem time_db : Cartesian.time 2 db = 0 := by
  simp [Cartesian.time,db,Divergence.dx,Cartesian.e]

theorem clockMap_smooth (a : ℝ) {g : Point → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (clockMap a g) :=
  (contDiff_id.add (((Cartesian.time 2).contDiff.mul (hg.sub contDiff_const)).smul
    contDiff_const)).add contDiff_const

/-- The graph-clock field restricted to s is the actual datum on
the graph of height a+s*g. -/
theorem clockMap_event (a : ℝ) (g : Point → ℝ) (s : ℝ)
    (x : GraphVector.Space) :
    clockMap a g (GraphVector.event s x) =
      GraphVector.event (a+s*g (GraphVector.event s x)) x := by
  have hclock : Cartesian.time 2 (GraphVector.event s x) = s :=
    GraphVector.clock_event s x
  simp only [clockMap,hclock]
  let w := g (GraphVector.event s x)
  change s • dt + Cartesian.spatial 2 x + (s*(w-1)) • dt + a • dt =
    (a+s*w) • dt + Cartesian.spatial 2 x
  rw [show a+s*w = s+s*(w-1)+a by ring,add_smul,add_smul]
  abel

theorem clockMap_long (a : ℝ) (g : Point → ℝ) (z : Point) :
    label (clockMap a g z) = label z := by
  simp [clockMap,map_add,map_smul,
    PressureRows.label_t]

theorem clockMap_shift_normal (a : ℝ) (g : Point → ℝ)
    (h : ∀ (z : Point) (r : ℝ), g (z+r • db) = g z) (z : Point) (r : ℝ) :
    clockMap a g (z+r • db) = clockMap a g z+r • db := by
  simp only [clockMap,
    map_add,map_smul,time_db,smul_zero,add_zero,h z r]
  abel

/-- In the actual affine clock, the graph map changes just the
longitudinal label. This is an equality of functions, not of values
at a single comparison point. -/
theorem raw_trace_pull (q : Chart) (a : ℝ) (g : Point → ℝ)
    (h : ∀ (z : Point) (r : ℝ), g (z+r • db) = g z) :
    q.U ∘ clockMap a g = (q.u ∘ clockMap a g) ∘ map (q.Φ ∘ clockMap a g) := by
  funext z
  let κ := clockMap a g
  let r := q.Φ (κ z)-label z
  have e : map (q.Φ ∘ κ) z = z+r • db := rfl
  change q.u (q.graph (κ z)) = q.u (κ (map (q.Φ ∘ κ) z))
  rw [e]
  change q.u (q.graph (clockMap a g z)) = q.u (clockMap a g (z+r • db))
  rw [clockMap_shift_normal a g h z r]
  unfold Chart.graph
  rw [clockMap_long]

theorem actual_normal_spacing (q : Chart) (a : ℝ) (g : Point → ℝ) (z : Point)
    (hg : DifferentiableAt ℝ g z) (hflat : D db g z = 0)
    (hΦ : DifferentiableAt ℝ q.Φ (clockMap a g z)) :
    J (q.Φ ∘ clockMap a g) z = q.J (clockMap a g z) := by
  have ht : HasD z db (Cartesian.time 2) 0 :=
    ⟨(Cartesian.time 2).differentiableAt,by rw [D,(Cartesian.time 2).fderiv,time_db]⟩
  have hx : HasD z db (fun x : Point => x) db := ⟨differentiableAt_id,by simp [D]⟩
  have hh : HasD z db g 0 := (HasD.eval hg db).change hflat
  have H := (hx.add ((ht.smul (hh.sub (HasD.const z db (1:ℝ)))).smul
    (HasD.const z db dt))).add (HasD.const z db (a • dt))
  have hc : HasD z db (clockMap a g) db := by
    apply H.change
    simp
  exact ((HasD.eval hΦ db).comp hc).value

/-- The two families of input bounds are measured in the pulled chart.
The words in the conclusion use the Cartesian spatial basis of the
straightened graph. The physical state in the conclusion is not scaled. -/
theorem actual_affine_core_words {S : Type} (q : S → Chart) (a : S → ℝ)
    (g : S → Point → ℝ) (z : S → Point) (N : ℕ) {m M : ℝ}
    (hm : 0 < m)
    (hg : ∀ p, ContDiff ℝ ∞ (g p))
    (hInv : ∀ (p : S) (x : Point) (r : ℝ), g p (x+r • db) = g p x)
    (hflat : ∀ p, D db (g p) (z p) = 0)
    (hs : ∀ p, Smooth (q p) (clockMap (a p) (g p) (z p)))
    (hJ : ∀ p, (q p).J (clockMap (a p) (g p) (z p)) ∈ Icc m M)
    (hX : SmoothJetBound z N (fun p => (q p).Φ ∘ clockMap (a p) (g p)))
    (hU : SmoothJetBound z N (fun p => (q p).U ∘ clockMap (a p) (g p)))
    (α : List (Fin 3)) (hα : α.length ≤ N) :
    Bound (fun p => jet (α.map some) ((q p).u ∘ clockMap (a p) (g p))
      (map ((q p).Φ ∘ clockMap (a p) (g p)) (z p))) := by
  let κ := fun p => clockMap (a p) (g p)
  let X := fun p => (q p).Φ ∘ κ p
  let f := fun p => (q p).u ∘ κ p
  have he (p : S) : f p ∘ map (X p) = (q p).U ∘ κ p :=
    (raw_trace_pull (q p) (a p) (g p) (hInv p)).symm
  have hV : SmoothJetBound z N (fun p => f p ∘ map (X p)) :=
    hU.germ (fun p => EventuallyEq.of_eq (he p))
  refine spatial_word_bound hX (fun p => ?_) hV (M := M) hm (fun p => ?_) α hα
  · have hmap : κ p (map (X p) (z p)) = (q p).graph (κ p (z p)) := by
      let r := (q p).Φ (κ p (z p))-label (z p)
      change clockMap (a p) (g p) (z p+r • db) =
        (q p).graph (clockMap (a p) (g p) (z p))
      rw [clockMap_shift_normal (a p) (g p) (hInv p)]
      unfold Chart.graph
      rw [clockMap_long]
    have hp := (hs p).physical
    rw [← hmap] at hp
    exact hp.comp _ (clockMap_smooth (a p) (hg p)).contDiffAt
  · change J ((q p).Φ ∘ clockMap (a p) (g p)) (z p) ∈ Icc m M
    rw [actual_normal_spacing (q p) (a p) (g p) (z p)
      ((hg p).differentiable (by simp) _) (hflat p) ((hs p).graph.differentiableAt (by simp))]
    exact hJ p

end MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace.actual_affine_core_words
