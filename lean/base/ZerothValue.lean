import SlabCone

/-!
# Recovering pointwise equality from the weighted energy

At unit cutoff scale the weight is one at distance at least one from
each moving end. To compare two periodic fields at an arbitrary point,
we reduce their transverse coordinates by the same translation.
-/
namespace Cusp.Reg.Cone
open Set MeasureTheory Strip

variable {D : Type*} {κ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {n : ℕ} {lo up : Point n} {k : Fin (n+1)} {e : κ → D} {t : κ}
  {σ : Fin (n+1) → κ} {a b : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D}

/-- Only the part of the slice between the moving ends needs estimates
on the density. Elsewhere the weighted density vanishes locally. -/
theorem cut_zero (d : Cone lo up e t σ o L k a b) {h : ℝ} {Y : D → ℝ}
    (regular : ∀ z ∈ Icc (d.left h) (d.right h), ContinuousAt Y (o h + L z))
    (positive : ∀ z ∈ Icc (d.left h) (d.right h), 0 ≤ Y (o h + L z))
    (bound : (∫ z, (d.cut 1 * Y) (liftCell lo up o L h z) ∂Cell.cellVolume lo up) ≤ 0) :
    ∀ z ∈ Icc lo up, d.left h k + 1 ≤ z k → z k + 1 ≤ d.right h k → Y (o h + L z) = 0 := by
  let X := fun z => o h + L z
  let f := (d.cut 1 * Y) ∘ X
  have chart : Continuous X := continuous_const.add L.continuous
  have good (z) (hz : z ∈ Icc lo up) : ContinuousAt (d.cut 1 * Y) (X z) ∧ 0 ≤ f z := by
    by_cases inside : z ∈ Icc (d.left h) (d.right h)
    · exact ⟨(gate_smooth d.π d.ρ a (lo k) (up k) d.ν 1).continuous.continuousAt.mul
        (regular z inside),mul_nonneg (gate_nonneg _ _ _ _ _ _ _ _) (positive z inside)⟩
    · have eq := d.cut_current 1 hz inside Y
      exact ⟨continuousAt_const.congr_of_eventuallyEq eq,eq.eq_of_nhds.ge⟩
  have cont : ContinuousOn f (Icc lo up) :=
    fun z hz => ((good z hz).1.comp (x := z) chart.continuousAt).continuousWithinAt
  have nonneg (z) (hz : z ∈ Icc lo up) : 0 ≤ f z := (good z hz).2
  have zero := cell_zero_of_integral_zero d.cell.widths cont nonneg
    (le_antisymm bound (integral_nonneg fun z => nonneg z.val z.property))
  intro z hz left right
  have eq : d.cut 1 (o h + L z) = 1 := by
    rw [d.cut_eval,Nat.cast_one,one_mul,one_mul,coneStep_one (le_sub_iff_add_le'.mpr left),
      coneStep_one (le_sub_iff_add_le'.mpr right),one_mul]
  simpa only [f,X,Function.comp_apply,Pi.mul_apply,eq,one_mul] using zero z hz

end Cusp.Reg.Cone

namespace Cusp.Cartesian
open Set SimpleWave Strip

variable {n : ℕ} {R : ℝ} {period : Fin n → ℝ} {E : Type} {U V : Space n → E}

/-- Reduce only transverse coordinates, keeping the longitudinal coordinate
even when the point lies outside the reference cell. -/
theorem spatial_pair (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (perU : ∀ i, Function.Periodic U ((axes hr period hp).period i))
    (perV : ∀ i, Function.Periodic V ((axes hr period hp).period i)) (x : Space n) :
    ∃ z : Point n, z 0 = longitudinal n x ∧ (∀ i : Fin n, z i.succ ∈ Icc 0 (period i)) ∧
      U x = U (Axes.origin e none (time n x) + spatial n z) ∧
      V x = V (Axes.origin e none (time n x) + spatial n z) := by
  let ax := axes hr period hp
  have both (i) : Function.Periodic (fun p => (U p,V p)) (ax.period i) :=
    fun p => Prod.ext (perU i p) (perV i p)
  obtain ⟨w,Δ,loc,_,_,shift⟩ := ax.representative_exists _ (axes_span hr period hp) both x
  let z := w.val + (longitudinal n x - w.val 0) • (Pi.single 0 1 : Point n)
  have point : ax.representative (time n x,longitudinal n x) w =
      Axes.origin e none (time n x) + spatial n z := by
    unfold Axes.representative
    rw [(ax.at_point (time n x) w).2]
    simp only [Axes.point,ax,axes_k,axes_L,z,map_add,map_smul,spatial_single,add_assoc]
  rw [point] at loc
  have eq := (congrArg (fun p => (U p,V p)) loc).trans (shift _)
  refine ⟨z,by simp [z],?_,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  intro i
  have same : z i.succ = w.val i.succ := by simp [z,Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
  rw [same]
  exact ⟨w.property.1 i.succ,w.property.2 i.succ⟩

end Cusp.Cartesian
