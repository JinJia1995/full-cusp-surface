import BranchSystem

/-!
# Uniform spatial bounds on a physical slab

At fixed time, one common translation puts the two fields in the same
period cell. The Sobolev constant therefore works on the full transverse
cover. For the plane datum it suffices to bound the derivatives on one
longitudinal segment, since the two exterior germs are constant.
-/
namespace Cusp.Cartesian
open Set Filter SimpleWave Strip Chain
open scoped Topology ContDiff

variable {n K N : ℕ} {R a : ℝ} {period : Fin n → ℝ} {E : Type}

theorem mem_of_cylinder (hr : 0 < R) (hp : ∀ i, 0 < period i)
    {U : Space n → E} {H : Set E} (per : ∀ i, Function.Periodic U ((axes hr period hp).period i))
    (x : Space n) (h : ∀ z, U ((axes hr period hp).cylinder (time n x) z) ∈ H) :
    U x ∈ H := by
  obtain ⟨z,Δ,eq,shift,_⟩ := (axes hr period hp).cylinder_pair (axes_span hr period hp) per per x
  rw [eq,shift]
  exact h z

section Slab

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The cell used for the mass can have a different longitudinal
half-width from the cell used to specify the periods. -/
theorem slab_low (hr : 0 < R) (hp : ∀ i, 0 < period i) (ha : 0 < a)
    (hN : K + Weights.sob (n+1) ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U V : Space n → E, ContDiff ℝ ∞ U → ContDiff ℝ ∞ V →
      (∀ i, Function.Periodic U ((axes hr period hp).period i)) →
      (∀ i, Function.Periodic V ((axes hr period hp).period i)) →
      ∀ t x, time n x = t → |longitudinal n x| ≤ a →
      ∀ α : List (Index n), α.length ≤ K+1 → none ∉ α →
      ‖mixed e α U x - mixed e α V x‖ ≤ C * Real.sqrt
        (Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n) U V t) := by
  let ax := axes ha period hp
  have sides (i) : lower a i < upper a period i := sub_pos.mp (ax.positive.trans_le (ax.fits i))
  obtain ⟨C,hC,embed⟩ := Reg.low_uniform (E := E) sides (spatial n) e none some
    (fun _ => Option.some_ne_none _) spatial_single hN
  refine ⟨C,hC,?_⟩
  intro U V hu hv pu pv t x ht hx α hα hn
  have pair (i) : Function.Periodic (fun p => (U p,V p)) (ax.period i) := by
    have he : ax.period i = (axes hr period hp).period i := by simp [ax]
    rw [he]
    exact fun p => Prod.ext (pu i p) (pv i p)
  obtain ⟨z,Δ,loc,_,_,shift⟩ := ax.representative_exists _ (axes_span ha period hp) pair x
  obtain ⟨w,_,eq⟩ := ax.relabel (time n x) z (longitudinal n x) (abs_le.mp hx)
  have place : x = ax.point t w + Δ := by rw [← ht,eq]; exact loc
  have su : Function.Periodic U Δ := fun p => congrArg Prod.fst (shift p)
  have sv : Function.Periodic V Δ := fun p => congrArg Prod.snd (shift p)
  rw [place,Reg.level_periodic_word su,Reg.level_periodic_word sv]
  exact embed (Axes.origin e none t) U V hu hv α hα hn w

end Slab

section Profile

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω : Set E}

/-- A single bound for all words of order at most m, including the
empty word. Neither the period cell nor the time enters the bound. -/
theorem profile_bound (prof : Branch.Profile A f w x₀ Ω) (m : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : Space n, ∀ α : List (Index n), α.length ≤ m →
      ‖mixed e α (f ∘ longitudinal n) x‖ ≤ L := by
  obtain ⟨r,flat⟩ := prof.stationary
  let b := |r| + 1
  have gap : r < b := (le_abs_self r).trans_lt (lt_add_one _)
  have hb : 0 < b := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  let X : ℝ → Unit → Space n := fun s _ => s • e (some 0)
  have chart : Continuous (Function.uncurry X) := continuous_fst.smul continuous_const
  have read (s) : longitudinal n (X s ()) = s := by simp [X,longitudinal,e]
  let g := f ∘ longitudinal n
  have smooth : ContDiff ℝ ∞ g := prof.smooth.comp (longitudinal n).contDiff
  obtain ⟨L,bound⟩ := StripNorm.compact_word_bound e m chart (f := g) (t₀ := -b) (t₁ := b)
    (fun _ _ _ => smooth.contDiffAt)
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro x α hα
  have move (s : ℝ) (hs : s ∈ Icc (-b) b)
      (eq : g =ᶠ[𝓝 x] fun u => g (u + (X s () - x))) : ‖mixed e α g x‖ ≤ max L 0 := by
    have jet := (Germ.mixed_eventuallyEq e α eq).eq_of_nhds
    rw [StripNorm.mixed_translate] at jet
    change mixed e α g x = mixed e α g (x + (X s () - x)) at jet
    rw [add_sub_cancel] at jet
    rw [jet]
    exact (bound α hα s hs ()).trans (le_max_left _ _)
  have cont (s) : ContinuousAt (fun u => longitudinal n (u + (X s () - x))) x :=
    (longitudinal n).continuous.continuousAt.comp (continuousAt_id.add continuousAt_const)
  have here (s) : longitudinal n (x + (X s () - x)) = s := by rw [add_sub_cancel,read]
  have cx := (longitudinal n).continuous.continuousAt (x := x)
  by_cases right : r < longitudinal n x
  · refine move b ⟨(neg_lt_self hb).le,le_rfl⟩ ?_
    have h : r < longitudinal n (x + (X b () - x)) := by rw [here]; exact gap
    filter_upwards [cx.eventually (Ioi_mem_nhds right), (cont b).eventually (Ioi_mem_nhds h)]
      with u hu hv
    exact flat _ _ (Or.inl ⟨le_of_lt hu,le_of_lt hv⟩)
  by_cases left : longitudinal n x < -r
  · refine move (-b) ⟨le_rfl,(neg_lt_self hb).le⟩ ?_
    have h : longitudinal n (x + (X (-b) () - x)) < -r := by rw [here]; exact neg_lt_neg gap
    filter_upwards [cx.eventually (Iio_mem_nhds left), (cont (-b)).eventually (Iio_mem_nhds h)]
      with u hu hv
    exact flat _ _ (Or.inr ⟨le_of_lt hu,le_of_lt hv⟩)
  refine move (longitudinal n x)
    ⟨(neg_le_neg gap.le).trans (le_of_not_gt left),(le_of_not_gt right).trans gap.le⟩ ?_
  apply Eventually.of_forall
  intro u
  simp only [g,Function.comp_apply,map_add,map_sub,read,sub_self,add_zero]

end Profile
end Cusp.Cartesian
