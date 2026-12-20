import RegData

/-!
# Modifying the Cauchy data near compression

We use one cutoff for the perturbed and the reference state. Its
transition can move with the entrance time. Derivative bounds on the
old reference are needed only where the cutoff is not locally zero.
-/
namespace Cusp.Reg
open Entry Chain Strip Set Filter
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {χ : D → ℝ} {u v : D → E} {p : E} {x : D}

def modify (χ : D → ℝ) (p : E) (u : D → E) (z : D) : E :=
  p + χ z • (u z - p)

theorem modify_smooth (p : E) (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (modify χ p u) :=
  contDiff_const.add (hχ.smul (hu.sub contDiff_const))

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem modify_mem {W : Set E} (hw : Convex ℝ W) (hp : p ∈ W) (hu : u x ∈ W)
    (hχ : χ x ∈ Icc (0 : ℝ) 1) : modify χ p u x ∈ W := by
  have hm := hw hp hu (sub_nonneg.mpr hχ.2) hχ.1 (sub_add_cancel 1 (χ x))
  rw [sub_smul,one_smul] at hm
  have eq : modify χ p u x = p - χ x • p + χ x • u x := by
    rw [modify,smul_sub]
    abel
  exact eq.symm ▸ hm

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem modify_one (p : E) (u : D → E) (hχ : χ x = 1) : modify χ p u x = u x := by
  rw [modify,hχ,one_smul,add_comm,sub_add_cancel]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem modify_zero (p : E) (u : D → E) (hχ : χ x = 0) : modify χ p u x = p := by
  rw [modify,hχ,zero_smul,add_zero]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem modify_sub (χ : D → ℝ) (p : E) (u v : D → E) (z : D) :
    (modify χ p u - modify χ p v) z = χ z • (u-v) z := by
  rw [Pi.sub_apply,Pi.sub_apply,modify,modify,add_sub_add_left_eq_sub,
    ← smul_sub,sub_sub_sub_cancel_right]

set_option maxHeartbeats 1200000 in
/-- Uniformity in the cutoff and the old reference is essential if
the entrance time varies. At a point with zero cutoff germ we can
replace the old reference by zero before taking any derivatives. -/
theorem modify_bound [DecidableEq κ] [Fintype κ] (e : κ → D) (t : κ) (N : ℕ) (p : E) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : D → ℝ) (v : D → E), ContDiff ℝ ∞ χ → ContDiff ℝ ∞ v →
      ∀ x : D, (∀ α ∈ Cell.spatialWords t (N+2), ‖mixed e α χ x‖ ≤ B) →
      (χ =ᶠ[𝓝 x] 0 ∨ ∀ α ∈ Cell.spatialWords t (N+2), ‖mixed e α v x‖ ≤ B) →
      ∀ α ∈ Cell.spatialWords t (N+2), ‖mixed e α (modify χ p v) x‖ ≤ C := by
  let S := Cell.spatialWords t (N+2)
  let I := {w : (D → ℝ) × (D → E) × D //
    ContDiff ℝ ∞ w.1 ∧ ContDiff ℝ ∞ w.2.1 ∧
      (∀ α ∈ S, ‖mixed e α w.1 w.2.2‖ ≤ B) ∧
      (∀ α ∈ S, ‖mixed e α w.2.1 w.2.2‖ ≤ B)}
  let x := fun i : I => i.val.2.2
  let χ := fun i : I => i.val.1
  let v := fun i : I => i.val.2.1
  have hc : Jet e t x x 0 (N+2) 0 (N+2) 0 χ χ := by
    refine ⟨fun i => i.property.1.contDiffAt,fun i => i.property.1.contDiffAt,?_⟩
    intro α ha count
    have ht : t ∉ α := fun h => (not_le.mpr (List.count_pos_iff.mpr h)) count
    refine ⟨B,hB,fun i => ?_⟩
    have hu := i.property.2.2.1 α (Cell.mem_spatialWords.mpr ⟨ha,ht⟩)
    exact ⟨hu,fun _ => hu,by rw [sub_self,norm_zero]; exact mul_nonneg hB (abs_nonneg _)⟩
  have hv : Jet e t x x 0 (N+2) 0 (N+2) 0 v v := by
    refine ⟨fun i => i.property.2.1.contDiffAt,fun i => i.property.2.1.contDiffAt,?_⟩
    intro α ha count
    have ht : t ∉ α := fun h => (not_le.mpr (List.count_pos_iff.mpr h)) count
    refine ⟨B,hB,fun i => ?_⟩
    have hu := i.property.2.2.2 α (Cell.mem_spatialWords.mpr ⟨ha,ht⟩)
    exact ⟨hu,fun _ => hu,by rw [sub_self,norm_zero]; exact mul_nonneg hB (abs_nonneg _)⟩
  have hp (a : E) : Jet e t x x 0 (N+2) 0 (N+2) 0 (fun _ _ => a) (fun _ _ => a) :=
    jet_const a
  have h := (hp p).add (hc.smul (hv.add (hp (-p))) (by omega))
  have word (α : S) := h.bound α.val (Cell.mem_spatialWords.mp α.property).1
    (List.count_eq_zero_of_not_mem (Cell.mem_spatialWords.mp α.property).2).le
  unfold Control at word
  choose C hC using word
  have hn (α : S) : 0 ≤ C α := (hC α).1
  have bound (i : I) (α : S) : ‖mixed e α.val (modify (χ i) p (v i)) (x i)‖ ≤ ∑ β, C β := by
    have hle : C α ≤ ∑ β, C β := Finset.single_le_sum (fun β _ => hn β) (Finset.mem_univ α)
    unfold modify
    simp only [sub_eq_add_neg]
    exact ((hC α).2 i).1.trans hle
  refine ⟨∑ α, C α,Finset.sum_nonneg (fun α _ => hn α),?_⟩
  intro f g hf hg z hz hreg α ha
  rcases hreg with hzero | hreg
  · have eg : modify f p g =ᶠ[𝓝 z] modify f p (0 : D → E) := by
      filter_upwards [hzero] with w hw
      change f w = 0 at hw
      rw [modify_zero p g hw,modify_zero p 0 hw]
    rw [(Germ.mixed_eventuallyEq e α eg).eq_of_nhds]
    exact bound ⟨(f,0,z),hf,contDiff_const,hz,fun β _ => by
      rw [mixed_zero]; exact (norm_zero (E := E)).le.trans hB⟩ ⟨α,ha⟩
  · exact bound ⟨(f,g,z),hf,hg,hz,hreg⟩ ⟨α,ha⟩

variable {n K N : ℕ} {e : κ → D} {t : κ}
  {o : ℝ → D} {L : Point n →L[ℝ] D} {M : ℝ}
  {U V : D → E}

namespace Region

variable (R : Region e t o L E K N M)

/-- We prescribe just the values of the data on the initial slice. -/
structure Cauchy (f U : D → E) : Prop where
  smooth : ContDiff ℝ ∞ U
  solves : ∀ s ∈ Icc R.start R.stop, ∀ z,
    Solves e t R.dir R.C U (liftCell R.lo R.up o L s z)
  trace : ∀ z ∈ Icc R.lo R.up, U (o R.start + L z) = f (o R.start + L z)

/-- The two conditions on the smooth reference used by the energy estimate. -/
structure Reference (V : D → E) : Prop where
  margin : ∀ s ∈ Icc R.start R.stop, ∀ z,
    Metric.closedBall (V (liftCell R.lo R.up o L s z)) R.gap ⊆ R.sys.W
  ref : ∀ s ∈ Icc R.start R.stop, ∀ z, ∀ α : List κ, α.length ≤ N+2 → t ∉ α →
    ‖mixed e α V (liftCell R.lo R.up o L s z)‖ + R.gap ≤ R.sys.L

structure Restart (χ : D → ℝ) (p : E) (u v U V : D → E) : Prop where
  left : R.Cauchy (modify χ p u) U
  right : R.Cauchy (modify χ p v) V
  ref : R.Reference V

variable {R}

theorem Restart.cutoff {pre aux : Region e t o L E K N M} {τ : ℝ}
    (h : aux.Restart χ p u v U V) (j : Join pre aux τ χ) :
    ∀ z ∈ Icc pre.lo pre.up, (U - V) (o τ + L z) = χ (o τ + L z) • (u-v) (o τ + L z) := by
  intro z hz
  have hz' : z ∈ Icc aux.lo aux.up := by rwa [j.left,j.right]
  rw [← j.restart,Pi.sub_apply,h.left.trace z hz',h.right.trace z hz']
  exact modify_sub χ p u v _

theorem Restart.exterior (h : R.Restart χ p u v U V)
    {z : Point n} (hz : z ∈ Icc R.lo R.up) (hχ : χ (o R.start + L z) = 1) :
    U (o R.start + L z) = u (o R.start + L z) ∧
    V (o R.start + L z) = v (o R.start + L z) := by
  rw [h.left.trace z hz,h.right.trace z hz,modify_one p u hχ,modify_one p v hχ]
  exact ⟨rfl,rfl⟩

theorem Restart.center (h : R.Restart χ p u v U V)
    {z : Point n} (hz : z ∈ Icc R.lo R.up) (hχ : χ (o R.start + L z) = 0) :
    U (o R.start + L z) = p ∧ V (o R.start + L z) = p := by
  rw [h.left.trace z hz,h.right.trace z hz,modify_zero p u hχ,modify_zero p v hχ]
  exact ⟨rfl,rfl⟩

/-- Replacing the end time keeps the cell and all coefficient bounds unchanged. -/
def withStop (R : Region e t o L E K N M) (b : ℝ) (hb : R.start ≤ b) :
    Region e t o L E K N M := { R with stop := b, times := hb }

/-- The local Cauchy input for a single prescribed datum. It gives neither
a comparison estimate nor bounds on the derivatives of the solution. -/
def LocalCauchy (R : Region e t o L E K N M) (f : D → E) : Prop :=
  ∃ b : ℝ, ∃ hb : R.start < b, ∃ U : D → E, (R.withStop b hb.le).Cauchy f U

/-- Doubling the initial margins leaves room for continuity in time. -/
structure InitialRoom [DecidableEq κ] [Fintype κ] (R : Region e t o L E K N M) (f : D → E) : Prop where
  margin : ∀ z ∈ Icc R.lo R.up,
    Metric.closedBall (f (o R.start + L z)) (2*R.gap) ⊆ R.sys.W
  ref : ∀ z ∈ Icc R.lo R.up, ∀ α ∈ Cell.spatialWords t (N+2),
    ‖mixed e α f (o R.start + L z)‖ + 2*R.gap ≤ R.sys.L

variable {f : D → E}

theorem Cauchy.shorter {a b : ℝ} {ha : R.start ≤ a} (hb : R.start ≤ b)
    (h : (R.withStop a ha).Cauchy f U) (hba : b ≤ a) :
    (R.withStop b hb).Cauchy f U :=
  ⟨h.smooth,fun s hs => h.solves s ⟨hs.1,hs.2.trans hba⟩,h.trace⟩

variable [DecidableEq κ] [Fintype κ]

theorem Cauchy.near_initial
    (h : R.Cauchy f V) (hf : ContDiff ℝ ∞ f)
    (span : ∀ j, j ≠ t → ∃ w, L w = e j) :
    ∀ᶠ s in 𝓝 R.start, ∀ α ∈ Cell.spatialWords t (N+2), ∀ z : Icc R.lo R.up,
      dist (mixed e α V (liftCell R.lo R.up o L s z))
        (mixed e α f (o R.start + L z.val)) < R.gap := by
  let X := liftCell R.lo R.up o L
  have hc : Continuous (Function.uncurry X) := R.chart.chart
  have all : ∀ᶠ s in 𝓝 R.start, ∀ α : Cell.spatialWords t (N+2),
      ∀ z ∈ (univ : Set (Icc R.lo R.up)),
        dist (mixed e α.val V (X s z)) (mixed e α.val f (o R.start + L z.val)) < R.gap := by
    apply eventually_all.mpr
    intro α
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    have hd := (Composition.smooth e α.val h.smooth).continuous.comp hc
    have hi : Continuous (fun p : ℝ × Icc R.lo R.up => o R.start + L p.2.val) :=
      continuous_const.add (L.continuous.comp (continuous_subtype_val.comp continuous_snd))
    have he := (Composition.smooth e α.val hf).continuous.comp hi
    have eq : mixed e α.val V (X R.start z) = mixed e α.val f (o R.start + L z.val) :=
      slice_words_Icc span h.smooth hf R.chart.widths h.trace α.val
        (Cell.mem_spatialWords.mp α.property).2 z.val z.property
    have hz : dist (mixed e α.val V (X R.start z))
        (mixed e α.val f (o R.start + L z.val)) < R.gap := by
      rw [eq,dist_self]
      exact R.pos
    exact ((hd.dist he).tendsto (R.start,z)).eventually (gt_mem_nhds hz)
  filter_upwards [all] with s hs
  exact fun α ha z => hs ⟨α,ha⟩ z (mem_univ _)

/-- Initial control with twice the desired margins suffices on a
positive interval. No uniform lower bound on its length is claimed. -/
theorem Cauchy.short_reference
    (h : R.Cauchy f V) (hf : ContDiff ℝ ∞ f)
    (span : ∀ j, j ≠ t → ∃ w, L w = e j) (room : R.InitialRoom f) :
    ∃ b : ℝ, R.start < b ∧ ∀ d : ℝ, ∀ hd : R.start ≤ d, d ≤ b →
      (R.withStop d hd).Reference V := by
  obtain ⟨r,hr,hsmall⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (h.near_initial hf span)
  refine ⟨R.start+r,lt_add_of_pos_right _ hr,?_⟩
  intro d hd hdb
  have control (s : ℝ) (hs : s ∈ Icc R.start d) :=
    hsmall (show s ∈ Metric.closedBall R.start r from by
      rw [Metric.mem_closedBall,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith only [hs.2,hdb])
  constructor
  · intro s hs z
    have hm : ([] : List κ) ∈ Cell.spatialWords t (N+2) :=
      Cell.mem_spatialWords.mpr ⟨Nat.zero_le _,by simp⟩
    have hb : dist (V (liftCell R.lo R.up o L s z)) (f (o R.start + L z.val)) < R.gap :=
      control s hs [] hm z
    exact (Metric.closedBall_subset_closedBall' (show R.gap +
      dist (V (liftCell R.lo R.up o L s z)) (f (o R.start + L z.val)) ≤ 2*R.gap by
        linarith only [hb])).trans (room.margin z.val z.property)
  · intro s hs z α ha ht
    have hm := Cell.mem_spatialWords.mpr ⟨ha,ht⟩
    have hb := (norm_sub_norm_le _ _).trans
      (show ‖mixed e α V (liftCell R.lo R.up o L s z) -
        mixed e α f (o R.start + L z.val)‖ ≤ R.gap by
          rw [← dist_eq_norm]; exact (control s hs α hm z).le)
    change ‖mixed e α V (liftCell R.lo R.up o L s z)‖ + R.gap ≤ R.sys.L
    linarith only [hb,room.ref z.val z.property α hm]

/-- Starting two local Cauchy solutions separately gives the common
restart on a possibly shorter interval. The cutoff identity follows
from their traces and requires no estimate of either solution. -/
theorem start_modified
    (span : ∀ j, j ≠ t → ∃ w, L w = e j) (hχ : ContDiff ℝ ∞ χ)
    (hv : ContDiff ℝ ∞ v) (room : R.InitialRoom (modify χ p v))
    (first : R.LocalCauchy (modify χ p u)) (second : R.LocalCauchy (modify χ p v)) :
    ∃ b : ℝ, ∃ hb : R.start < b, ∃ U V : D → E,
      (R.withStop b hb.le).Restart χ p u v U V := by
  obtain ⟨a,ha,U,hU⟩ := first
  obtain ⟨b,hb,V,hV⟩ := second
  obtain ⟨c,hc,bounds⟩ := hV.short_reference (modify_smooth p hχ hv) span
    ⟨room.margin,room.ref⟩
  have hc' : R.start < c := hc
  let d := min a (min b c)
  have hd : R.start < d := lt_min ha (lt_min hb hc')
  refine ⟨d,hd,U,V,hU.shorter hd.le (min_le_left _ _),
    hV.shorter hd.le ((min_le_right _ _).trans (min_le_left _ _)),?_⟩
  exact bounds d hd.le ((min_le_right _ _).trans (min_le_right _ _))

end Region
end
end Cusp.Reg
