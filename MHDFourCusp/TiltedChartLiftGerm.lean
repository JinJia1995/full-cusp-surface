import MHDFourCusp.TiltedChartTrial
import MHDFourCusp.TiltedChartOpenSmooth

/-!
# Common physical entrance jets for different trial clocks

At a representative of the given angle, the two pressure graphs meet
and read the same physical solution germ. One fixed translation then
works on a whole neighbourhood of the lifted angle, including at a
period seam. No derivative of either trial clock is compared.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open PressureRows (Axis Chart db dy)

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart}
  {t₀ ε : ℝ} {i : Family} {a b : Strip.Point 2}
  {g g' : Icc a b → ℝ} {w v : Budget}

theorem Trial.initial_spacing_germ (d : Trial u q₀ t₀ i ε g w)
    (e : Trial u q₀ t₀ i ε g' v) (y : Icc a b) :
    d.q.J =ᶠ[𝓝 (atLabel t₀ y)] e.q.J := by
  have hd := d.data 0 ⟨le_rfl,d.pos⟩ y
  have he := e.data 0 ⟨le_rfl,e.pos⟩ y
  simp only [d.clock,e.clock,zero_mul,add_zero] at hd he
  have pos := (d.initial y).trans (e.initial y).symm
  have meet : d.q.graph (atLabel t₀ y) = e.q.graph (atLabel t₀ y) := by
    simp only [Chart.graph,pos]
  have field : d.q.u =ᶠ[𝓝 (d.q.graph (atLabel t₀ y))] e.q.u :=
    hd.2.2.2.2.2.trans (by rw [meet]; exact he.2.2.2.2.2.symm)
  have germ := chart_germ_at_meeting (by rw [d.row,e.row]) hd.1 he.1 pos field
  exact (germ.fderiv (𝕜 := ℝ)).mono fun _ h => DFunLike.congr_fun h db

theorem Trial.lift_germ (d : Trial u q₀ t₀ i ε g w) (e : Trial u q₀ t₀ i ε g' v)
    (per : ∀ j : Axis, Function.Periodic d.q.Φ ((2*Real.pi) • dy j))
    (per' : ∀ j : Axis, Function.Periodic e.q.Φ ((2*Real.pi) • dy j))
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (θ : Angles) {l : ℝ} (hl : l ∈ Icc (a 0) (b 0)) :
    liftedSpacing d.q t₀ =ᶠ[𝓝 ((0,θ,l) : FullSine.X)] liftedSpacing e.q t₀ := by
  obtain ⟨y,hy,hzero,hcos⟩ := History.angle_label lo up θ (z := (0,0))
    (by norm_num [FullLeaves.Well.inWell]) hl
  have sin (j : Fin 2) : Real.sin (y.val j.succ - θ j) = 0 := by
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨congrArg Prod.fst hzero,congrArg Prod.snd hzero⟩
  let labels : FullSine.X → Strip.Point 2 :=
    fun x => Fin.cases x.2.2 (fun j => x.2.1 j + (y.val j.succ - θ j))
  let back := fun x : FullSine.X => atLabel (t₀+x.1) (labels x)
  have shift (q : Chart) (hp : ∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j)) :
      liftedSpacing q t₀ = q.J ∘ back := by
    funext x
    have arg (j : Fin 2) : labels x j.succ - x.2.1 j = y.val j.succ - θ j := by
      simp [labels]
    have eq := liftedSpacing_eq q t₀ hp x.2.1 (labels x)
      (fun j => by rw [arg]; exact hcos j) x.1
    simp only [arg,sin,Real.arcsin_zero,add_zero] at eq
    exact eq
  have lab : Continuous labels := by
    apply continuous_pi
    intro j
    cases j using Fin.cases with
    | zero => exact continuous_snd.snd
    | succ j =>
      simp only [labels,Fin.cases_succ]
      fun_prop
  have cont : Continuous back :=
    ((continuous_const.add continuous_fst).smul continuous_const).add
      ((Cartesian.spatial 2).continuous.comp lab)
  have base : labels (0,θ,l) = y.val := by
    funext j
    cases j using Fin.cases with
    | zero => exact hy.symm
    | succ j => simp [labels]
  have ht : Tendsto back (𝓝 (0,θ,l)) (𝓝 (atLabel t₀ y)) := by
    have eq : back (0,θ,l) = atLabel t₀ y := by simp only [back,base,add_zero]
    rw [← eq]
    exact cont.continuousAt
  rw [shift d.q per,shift e.q per']
  exact (d.initial_spacing_germ e y).comp_tendsto ht

theorem Trial.lift_jet (d : Trial u q₀ t₀ i ε g w) (e : Trial u q₀ t₀ i ε g' v)
    (per : ∀ j : Axis, Function.Periodic d.q.Φ ((2*Real.pi) • dy j))
    (per' : ∀ j : Axis, Function.Periodic e.q.Φ ((2*Real.pi) • dy j))
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (θ : Angles) {l : ℝ} (hl : l ∈ Icc (a 0) (b 0)) (n : ℕ) :
    iteratedFDeriv ℝ n (liftedSpacing d.q t₀) (0,θ,l) =
      iteratedFDeriv ℝ n (liftedSpacing e.q t₀) (0,θ,l) := by
  have h := d.lift_germ e per per' lo up θ hl
  have eq := (h.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) h.eq_of_nhds n
  simpa only [iteratedFDerivWithin_univ] using eq

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Trial.lift_germ
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Trial.lift_jet
