import MHDFourCusp.EntranceCellWeak
import EntryTransfer

/-!
# Uniform jets at a moving plane point

A different smallness threshold is allowed at each fixed order. We keep
the two old coordinates until the last step. The coordinate change will
only use multiplication, addition and smooth functions on a fixed range.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Chain Filter Set Topology
open scoped ContDiff

/-- False denotes time, true denotes the original ray label. -/
def axis : Bool → ℝ × ℝ
  | false => (1,0)
  | true => (0,1)

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure PlaneJets (l : Filter I) (x : I → ℝ × ℝ) (n : ℕ) (f : I → ℝ × ℝ → E) : Prop where
  reg : ∀ c, ContDiffAt ℝ ∞ (f c) (x c)
  bound : ∀ α : List Bool, α.length ≤ n → Uniform l (fun c => mixed axis α (f c) (x c))

namespace PlaneJets
variable {l : Filter I} {x : I → ℝ × ℝ} {n : ℕ}
  {f g : I → ℝ × ℝ → E} {u : I → ℝ × ℝ → F}

theorem at_zero (h : PlaneJets l x n f) : Uniform l (fun c => f c (x c)) :=
  h.bound [] (Nat.zero_le _)

theorem zero (hr : ∀ c, ContDiffAt ℝ ∞ (f c) (x c)) (hv : Uniform l (fun c => f c (x c))) :
    PlaneJets l x 0 f := by
  refine ⟨hr,?_⟩
  rintro (_|⟨j,α⟩) ha
  · exact hv
  · simp at ha

theorem step (hr : ∀ c, ContDiffAt ℝ ∞ (f c) (x c)) (hv : Uniform l (fun c => f c (x c)))
    (hd : ∀ j, PlaneJets l x n (fun c => directional axis j (f c))) :
    PlaneJets l x (n+1) f := by
  refine ⟨hr,?_⟩
  intro α ha
  cases α with
  | nil => exact hv
  | cons j α =>
    simp only [mixed_cons]
    exact (hd j).bound α (Nat.le_of_succ_le_succ ha)

theorem dir (h : PlaneJets l x (n+1) f) (j : Bool) :
    PlaneJets l x n (fun c => directional axis j (f c)) := by
  refine ⟨fun c => Cusp.Entry.dir_smooth axis j (h.reg c),?_⟩
  intro α ha
  simpa only [mixed_cons] using h.bound (j::α) (Nat.succ_le_succ ha)

theorem less (h : PlaneJets l x (n+1) f) : PlaneJets l x n f :=
  ⟨h.reg,fun α ha => h.bound α (ha.trans (Nat.le_succ _))⟩

theorem congr (h : PlaneJets l x n f) (he : ∀ c, f c =ᶠ[𝓝 (x c)] g c) :
    PlaneJets l x n g :=
  ⟨fun c => (h.reg c).congr_of_eventuallyEq (he c).symm,
    fun α ha => (h.bound α ha).congr (Eventually.of_forall fun c =>
      (Germ.mixed_eventuallyEq axis α (he c)).self_of_nhds)⟩

theorem add (h : PlaneJets l x n f) (k : PlaneJets l x n g) :
    PlaneJets l x n (fun c y => f c y + g c y) := by
  induction n generalizing f g with
  | zero => exact zero (fun c => (h.reg c).add (k.reg c)) (h.at_zero.add k.at_zero)
  | succ n ih =>
    refine step (fun c => (h.reg c).add (k.reg c)) (h.at_zero.add k.at_zero) ?_
    intro j
    exact (ih (h.dir j) (k.dir j)).congr (fun c =>
      Cusp.Entry.add_dir axis j (h.reg c) (k.reg c))

theorem prod (h : PlaneJets l x n f) (k : PlaneJets l x n u) :
    PlaneJets l x n (fun c y => (f c y,u c y)) := by
  induction n generalizing f u with
  | zero => exact zero (fun c => (h.reg c).prodMk (k.reg c)) (h.at_zero.prod k.at_zero)
  | succ n ih =>
    refine step (fun c => (h.reg c).prodMk (k.reg c)) (h.at_zero.prod k.at_zero) ?_
    intro j
    exact (ih (h.dir j) (k.dir j)).congr (fun c =>
      Cusp.Entry.dir_prod axis j (h.reg c) (k.reg c))

theorem pi {J : Type} [Fintype J] {v : I → ℝ × ℝ → J → E}
    (h : ∀ j, PlaneJets l x n (fun c y => v c y j)) : PlaneJets l x n v := by
  induction n generalizing v with
  | zero =>
    exact zero (fun c => contDiffAt_pi.mpr fun j => (h j).reg c)
      (Uniform.pi fun j => (h j).at_zero)
  | succ n ih =>
    have hr (c) : ContDiffAt ℝ ∞ (v c) (x c) := contDiffAt_pi.mpr fun j => (h j).reg c
    refine step hr (Uniform.pi fun j => (h j).at_zero) ?_
    intro j
    apply ih
    intro r
    exact ((h r).dir j).congr (fun c => Cusp.Entry.dir_pi axis j (hr c) r)

theorem apply {A : I → ℝ × ℝ → E →L[ℝ] F}
    (h : PlaneJets l x n A) (k : PlaneJets l x n f) :
    PlaneJets l x n (fun c y => A c y (f c y)) := by
  induction n generalizing A f with
  | zero => exact zero (fun c => (h.reg c).clm_apply (k.reg c)) (h.at_zero.apply k.at_zero)
  | succ n ih =>
    refine step (fun c => (h.reg c).clm_apply (k.reg c)) (h.at_zero.apply k.at_zero) ?_
    intro j
    exact ((ih h.less (k.dir j)).add (ih (h.dir j) k.less)).congr (fun c =>
      Cusp.Entry.apply_dir axis j (h.reg c) (k.reg c))

theorem const {v : I → E} (h : Uniform l v) :
    PlaneJets l x n (fun c _ => v c) := by
  induction n generalizing v with
  | zero => exact zero (fun _ => contDiffAt_const) h
  | succ n ih =>
    refine step (fun _ => contDiffAt_const) h ?_
    intro j
    apply (ih (Uniform.const l (0:E))).congr
    intro c
    exact Eventually.of_forall fun y => by simp [directional]

theorem linear (h : PlaneJets l x n f) (A : E →L[ℝ] F) :
    PlaneJets l x n (fun c y => A (f c y)) :=
  (const (Uniform.const l A)).apply h

theorem smul {r : I → ℝ × ℝ → ℝ} (a : PlaneJets l x n r) (h : PlaneJets l x n f) :
    PlaneJets l x n (fun c y => r c y • f c y) :=
  (a.linear ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ E))).apply h

theorem mul {r s : I → ℝ × ℝ → ℝ} (a : PlaneJets l x n r) (b : PlaneJets l x n s) :
    PlaneJets l x n (fun c y => r c y * s c y) := a.smul b

theorem compact {G : E → F} {K : Set E} (h : PlaneJets l x n f)
    (hk : IsCompact K) (hm : ∀ c, f c (x c) ∈ K)
    (hg : ∀ z ∈ K, ContDiffAt ℝ ∞ G z) :
    PlaneJets l x n (fun c => G ∘ f c) := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
      (show ContinuousOn G K from fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    exact zero (fun c => (hg _ (hm c)).comp _ (h.reg c))
      (Uniform.of_le (C := C) (Eventually.of_forall fun c => hC _ (hm c)))
  | succ n ih =>
    have hp := ih h.less hg
    refine step (fun c => (hg _ (hm c)).comp _ (h.reg c)) hp.at_zero ?_
    intro j
    have hd := ih (G := fderiv ℝ G) h.less
      (fun z hz => (hg z hz).fderiv_right (m := ∞) (by simp))
    exact (hd.apply (h.dir j)).congr (fun c =>
      Cusp.Entry.comp_dir axis j (h.reg c) (hg _ (hm c)))

theorem smooth {G : E → F} {z : E} (h : PlaneJets l x n f)
    (ht : Tendsto (fun c => f c (x c)) l (𝓝 z)) (hz : ContDiffAt ℝ ∞ G z)
    (hg : ∀ c, ContDiffAt ℝ ∞ G (f c (x c))) :
    PlaneJets l x n (fun c => G ∘ f c) := by
  induction n generalizing F G with
  | zero =>
    exact zero (fun c => (hg c).comp _ (h.reg c))
      (Uniform.tendsto (hz.continuousAt.tendsto.comp ht))
  | succ n ih =>
    refine step (fun c => (hg c).comp _ (h.reg c))
      (Uniform.tendsto (hz.continuousAt.tendsto.comp ht)) ?_
    intro j
    have hd := ih (G := fderiv ℝ G) h.less (hz.fderiv_right (m := ∞) (by simp))
      (fun c => (hg c).fderiv_right (m := ∞) (by simp))
    exact (hd.apply (h.dir j)).congr (fun c =>
      Cusp.Entry.comp_dir axis j (h.reg c) (hg c))

end PlaneJets
end MHDFourCusp.Terminal.EntranceCell.Dilation
end
