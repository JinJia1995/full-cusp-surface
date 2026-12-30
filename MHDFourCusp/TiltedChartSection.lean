import MHDFourCusp.TiltedChartTrial

/-!
# A common interior section below both normal walls

Select a single nearly minimizing entrance label on the flat chart. Its
entire transverse section lies below the walls for every trial from the
same entrance, throughout that trial's open history. The entrance scale
is ε⁵¹, whereas both walls pay a positive multiple of ε⁴.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart db)

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart}
  {t₀ ε : ℝ} {i : Family} {a b : Strip.Point 2} {g h : Icc a b → ℝ} {w v : Budget}

/-- This comparison at the common origin does not require any sign
condition on the two lapse functions. -/
theorem Trial.same_initial_spacing (d : Trial u q₀ t₀ i ε g v)
    (e : Trial u q₀ t₀ i ε h w) (y : Icc a b) :
    d.q.J (d.F (atLabel 0 y)) = e.q.J (e.F (atLabel 0 y)) := by
  have hd := d.data 0 ⟨le_rfl,d.pos⟩ y
  have he := e.data 0 ⟨le_rfl,e.pos⟩ y
  simp only [d.clock,e.clock,zero_mul,add_zero] at hd he ⊢
  have pos := (d.initial y).trans (e.initial y).symm
  have meet : d.q.graph (atLabel t₀ y) = e.q.graph (atLabel t₀ y) := by
    simp only [Chart.graph,pos]
  have field : d.q.u =ᶠ[𝓝 (d.q.graph (atLabel t₀ y))] e.q.u :=
    hd.2.2.2.2.2.trans (by rw [meet]; exact he.2.2.2.2.2.symm)
  have germ := chart_germ_at_meeting (by rw [d.row,e.row]) hd.1 he.1 pos field
  exact DFunLike.congr_fun (germ.fderiv_eq (𝕜 := ℝ)) db

theorem Trial.wall_floor (d : Trial u q₀ t₀ i ε g v) (z : Icc a b)
    (hz : z.val 0 = a 0 ∨ z.val 0 = b 0) :
    v.d*v.Δ^2*ε^4 ≤ d.q.J (d.F (atLabel 0 z)) := by
  have side : v.Δ*ε^2 ≤ |z.val 0| := by
    rcases hz with hz|hz
    · rw [hz]
      exact (le_neg.mpr d.left).trans (neg_le_abs _)
    · rw [hz]
      exact d.right.trans (le_abs_self _)
  have sq := pow_le_pow_left₀ (mul_nonneg v.hΔ.le (sq_nonneg ε)) side 2
  rw [sq_abs] at sq
  exact (show v.d*v.Δ^2*ε^4 = v.d*(v.Δ*ε^2)^2 by ring).trans_le
    ((mul_le_mul_of_nonneg_left sq v.hd.le).trans (d.floor z))

/-- Each of the two labels can move by at most one cone width over
the whole interval. This comparison uses neither endpoint values of
the pressure chart nor differentiability of its label minimum. -/
private theorem section_drift {s T : ℝ} {m : ℝ → ℝ} {G : Icc a b → ℝ}
    {J : ℝ → Icc a b → ℝ} (last : LastSpacing i ε 0 T J m G) (he : 0 < ε)
    (hs : s ∈ Ico 0 T) (y z : Icc a b) :
    J s y - J s z ≤ J 0 y - J 0 z + 2*((51/49)*fastFactor i)*ε^51 := by
  have ht : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hs.1.trans_lt hs.2⟩
  have bound (t) (h : t ∈ Ico 0 T) :
      fastFactor i*ε*(T-t) ≤ (51/49)*fastFactor i*ε^51 := by
    have span : T-t ≤ (51/49)*ε^50 := (sub_le_sub_left h.1 T).trans last.duration
    exact (mul_le_mul_of_nonneg_left span (mul_pos (fastFactor_pos i) he).le).trans_eq (by ring)
  have nn (t) (h : t ∈ Ico 0 T) : 0 ≤ clockFactor i*ε*(T-t) :=
    mul_nonneg (mul_pos (clockFactor_pos i) he).le (sub_nonneg.mpr h.2.le)
  linarith only [(last.cone s hs y).2,(last.cone 0 ht y).1,
    (last.cone 0 ht z).2,(last.cone s hs z).1,bound s hs,bound 0 ht,nn s hs,nn 0 ht]

theorem section_margin (i : Family) (w v : Budget) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} (flat : Trial u q₀ t₀ i ε (fun _ : Icc a b => 1) w),
      (∀ y z : Icc a b, y.val 0 = z.val 0 →
        |flat.q.J (flat.F (atLabel 0 y)) - flat.q.J (flat.F (atLabel 0 z))| ≤ w.J₀*ε^52) →
      ∃ l ∈ Icc (a 0) (b 0), ∀ {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g v) {m G},
        LastSpacing i ε 0 d.T (fun s (y : Icc a b) => d.q.J (d.F (atLabel s y))) m G →
        ∀ s ∈ Ico 0 d.T, ∀ y z : Icc a b, y.val 0 = l →
          (z.val 0 = a 0 ∨ z.val 0 = b 0) →
          d.q.J (d.F (atLabel s y)) < d.q.J (d.F (atLabel s z)) := by
  let cost := fun e : ℝ => ((51/50)*i.k + 1 + w.J₀*e + 2*((51/49)*fastFactor i))*e^47
  have small : ∀ᶠ ε : ℝ in 𝓝 0, cost ε < v.d*v.Δ^2 :=
    (show ContinuousAt cost 0 by unfold cost; fun_prop).eventually_lt continuousAt_const
      (by simpa [cost] using mul_pos v.hd (pow_pos v.hΔ 2))
  filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with ε he fee
  change 0 < ε at he
  intro P u q₀ t₀ a b flat osc
  let J := fun y : Icc a b => flat.q.J (flat.F (atLabel 0 y))
  have hab : a ≤ b := fun j => (flat.sides j).le
  letI : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr hab⟩⟩
  have low : sInf (range J) ≤ (51/50)*i.k*ε^51 := flat.low
  have gap : sInf (range J) < ((51/50)*i.k+1)*ε^51 := by
    linarith only [low,pow_pos he 51]
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_csInf_lt (range_nonempty J) gap
  refine ⟨x.val 0,⟨x.property.1 0,x.property.2 0⟩,?_⟩
  intro g d m G last s hs y z hy hz
  have drift := section_drift last he hs y z
  rw [d.same_initial_spacing flat y] at drift
  have budget := mul_lt_mul_of_pos_right fee (pow_pos he 4)
  unfold cost at budget
  unfold J at hx
  linarith only [budget,hx,(abs_le.mp (osc y x hy)).2,d.wall_floor z hz,drift]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.section_margin
