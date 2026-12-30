import MHDFourCusp.TiltedRestart27TubeMap
import MHDFourCusp.TiltedMovingFinitePeriodic

/-!
# Physical pressure and both torus periods on the closed strip

The pressure offset is the actual pressure at a fixed reference
event of the limiting chart. All approximating offsets disappear
by subtracting the identity at that one event.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber (tubeLow_pos tubeHigh_pos pressure_coordinate)

theorem limit_periods (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ c A : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point} {t₀ : ℝ} {T : Angles → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c j) k (A j) (l j) (u j) ∧ (q j).e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε)) →
      t₀+ε^50/2 ≤ T 0 → Tendsto (fun j => t₀+S j 0) along (𝓝 (T 0)) →
      let r := ε^8
      let δ := ε^50/16
      let W := closedStrip (-r) r δ
      let φ := fun j => attach (S j) (h j).position
      let f := fun j => attach (S j) (h j).field
      let g := fun j => attach (S j) (fderiv ℝ (h j).field)
      let a := fun j => (h j).label
      let Φ := value φ
      let F := value f
      let G := value g
      let L := value a
      (∀ y ∈ W, Tendsto (fun j => φ j y) along (𝓝 (Φ y)) ∧
        Tendsto (fun j => f j y) along (𝓝 (F y)) ∧
        Tendsto (fun j => g j y) along (𝓝 (G y))) →
      (∃ C : ℝ, ∀ y ∈ W, ((fixedEigen i).scaled ε).ℓ (F y).1 = y.2.2+C ∧
        (F y).1 MHD.p = (ε*Pressure.slope i)*(y.2.2+C)) ∧
      (∀ j : Fin 2, Function.Periodic L (Pi.single j (2*Real.pi))) ∧
      ∀ y ∈ W, ∀ j : Fin 2, let y' := (y.1,y.2.1+Pi.single j (2*Real.pi),y.2.2)
        Φ y' = Φ y ∧ F y' = F y ∧ G y' = G y := by
  filter_upwards [b.attach_identity i hk,inner_radius (tubeLow_pos i hk)
      (tubeHigh_pos i b) b.hΔ] with ε identities short
  intro ξ d q l u ρ κ c A S Y t₀ T h start src time clock r δ W φ f g a Φ F G L limits
  have he := short.1
  let e := (fixedEigen i).scaled ε
  have window : ∀ᶠ j in along, δ ≤ S j 0/4 := by
    have late : t₀+ε^50/4 < T 0 := by linarith only [time,pow_pos he 50]
    filter_upwards [clock.eventually (lt_mem_nhds late)] with j hj
    change t₀+ε^50/4 < t₀+S j 0 at hj
    unfold δ
    linarith only [hj]
  have all (j) (hj : δ ≤ S j 0/4) := identities (h j) start (src j).1 (src j).2.1
    (src j).2.2.1 (src j).2.2.2.1 (src j).2.2.2.2.1 (src j).2.2.2.2.2.1
    δ r hj (short.2.1.trans (((h j).trial 0).right.trans_eq (src j).2.2.1))
  let o := ((0,0,0) : X)
  have mark : o ∈ W := by
    have hr : 0 < r := pow_pos he 8
    have hd : 0 < δ := div_pos (pow_pos he 50) (by norm_num)
    exact ⟨⟨neg_lt_zero.mpr hd,le_rfl⟩,neg_lt_zero.mpr hr,hr⟩
  have pressure (y) (hy : y ∈ W) : Tendsto (fun j => e.ℓ (f j y).1)
      along (𝓝 (e.ℓ (F y).1)) :=
    e.ℓ.continuous.continuousAt.tendsto.comp (limits y hy).2.1.fst_nhds
  refine ⟨⟨e.ℓ (F o).1,?_⟩,?_,?_⟩
  · intro y hy
    have gauge : e.ℓ (F y).1 = y.2.2+e.ℓ (F o).1 := by
      refine tendsto_nhds_unique (pressure y hy)
        (((pressure o mark).const_add y.2.2).congr' ?_)
      filter_upwards [window] with j hj
      obtain ⟨C,paid⟩ := (all j hj).1
      have row : (q j).e = e := (src j).2.2.2.2.2.2.1
      rw [row] at paid
      have zero : e.ℓ (f j o).1 = C := by simpa only [o,zero_add] using paid o mark
      rw [zero]
      exact (paid y hy).symm
    exact ⟨gauge,pressure_coordinate i he gauge⟩
  · intro j z
    have same : (fun n => a n (z+Pi.single j (2*Real.pi))) =ᶠ[along] fun n => a n z :=
      window.mono fun n hn => (all n hn).2.1 j z
    exact congrArg lim (Filter.map_congr same)
  intro y hy j y'
  have hy' : y' ∈ W := ⟨hy.1,hy.2⟩
  obtain ⟨px,pf,pg⟩ := limits y hy
  obtain ⟨qx,qf,qg⟩ := limits y' hy'
  have periods := window.mono fun n hn => (all n hn).2.2 y hy j
  exact ⟨tendsto_nhds_unique (qx.congr' (periods.mono fun _ h => h.1)) px,
    tendsto_nhds_unique (qf.congr' (periods.mono fun _ h => h.2.1)) pf,
    tendsto_nhds_unique (qg.congr' (periods.mono fun _ h => h.2.2)) pg⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.limit_periods
