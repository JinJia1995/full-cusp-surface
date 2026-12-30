import MHDFourCusp.TiltedMovingAbsolute

/-!
# Derivatives on an actual physical label interval

At positive elapsed time these are derivatives on both sides of each
interior label, including when the chosen angular representative is a
boundary point of the period cell.
-/
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CenteredPencil
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X ea)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Roof (below)
open Lifted (readSpacing)
open scoped ContDiff

variable {ε t₀ κ t l : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point} {z : Angles}
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

def fieldPoint (z : Angles) (t l : ℝ) := h.field (t-t₀,z,l)
def depth (z : Angles) (t l : ℝ) := fderiv ℝ h.field (t-t₀,z,l) ea
def first (z : Angles) (t l : ℝ) := (h.depth z t l).2.1.1
def second (z : Angles) (t l : ℝ) :=
  (fderiv ℝ (fderiv ℝ h.field) (t-t₀,z,l) ea ea).2.1.1
def column (z : Angles) (t l : ℝ) := (h.depth z t l).1

theorem physical_match (started : 0 < t₀)
    (ht : t ∈ Ico t₀ (t₀+T z)) (hl : l ∈ Icc (a 0) (b 0)) :
    h.spacingAt z t l = (h.fieldPoint z t l).2.1.1 ∧
    u.sol (h.physicalPoint z t l) = (h.fieldPoint z t l).1 := by
  let d := h.trial z
  let y := h.center z
  let a' : Icc a b := ⟨_,normalLabel_mem y hl⟩
  have phase (j : Fin 2) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z a' j := by
    obtain ⟨n,hn⟩ := h.phase z j
    exact ⟨n,hn⟩
  have hs : t-t₀ ∈ Ico 0 d.T := ⟨sub_nonneg.mpr ht.1,by
    rw [show d.T = T z from (h.time z).symm.trans (h.stop z),sub_lt_iff_lt_add,add_comm]; exact ht.2⟩
  have read : h.fieldPoint z t l = state d.q (d.F (atLabel (t-t₀) a')) :=
    congrArg Prod.snd (h.joint_read started z phase hs)
  have path := (h.physical_read started z ht hl).2.2.2.1
  rw [read]
  exact ⟨rfl,path.trans (d.data _ hs a').2.2.2.2.2.self_of_nhds.symm⟩

theorem letters (started : 0 < t₀)
    (sm : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field x)
    (ht : t ∈ Ioo t₀ (t₀+T z)) (hl : l ∈ Ioo (a 0) (b 0)) :
    HasDerivAt (h.longitudeAt z t) (h.spacingAt z t l) l ∧
    HasDerivAt (h.spacingAt z t) (h.first z t l) l ∧
    HasDerivAt (h.first z t) (h.second z t l) l ∧
    HasDerivAt (u.sol ∘ h.physicalPoint z t) (h.column z t l) l := by
  let d := h.trial z
  have hs : t-t₀ ∈ Ioo 0 (T z) := ⟨sub_pos.mpr ht.1,by rw [sub_lt_iff_lt_add,add_comm]; exact ht.2⟩
  have inside : (t-t₀,z,l) ∈ below T (a 0) (b 0) := ⟨hs.1,hs.2,hl⟩
  have same : ∀ᶠ x in 𝓝 l, h.spacingAt z t x = (h.fieldPoint z t x).2.1.1 ∧
      u.sol (h.physicalPoint z t x) = (h.fieldPoint z t x).1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hl] with x hx
    exact h.physical_match started ⟨ht.1.le,ht.2⟩ (Ioo_subset_Icc_self hx)
  have field := sm _ inside
  let line := fun x : ℝ => ((t-t₀,z,x) : X)
  have path : HasDerivAt line ea l :=
    (hasDerivAt_const l (t-t₀)).prodMk ((hasDerivAt_const l z).prodMk (hasDerivAt_id' l))
  have first := (field.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt l path
  have next := ((field.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt l path
  refine ⟨d.normalPosition_deriv (h.center z)
    ⟨hs.1.le,hs.2.trans_eq ((h.stop z).symm.trans (h.time z))⟩
    (Ioo_subset_Icc_self hl),?_,?_,?_⟩
  · exact (readSpacing.hasFDerivAt.comp_hasDerivAt l first).congr_of_eventuallyEq
      (same.mono fun _ eq => eq.1)
  · exact readSpacing.hasFDerivAt.comp_hasDerivAt l
      ((ContinuousLinearMap.apply ℝ Q ea).hasFDerivAt.comp_hasDerivAt l next)
  · exact ((ContinuousLinearMap.fst ℝ State _).hasFDerivAt.comp_hasDerivAt l first).congr_of_eventuallyEq
      (same.mono fun _ eq => eq.2)

#print axioms physical_match
#print axioms letters
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CenteredPencil
end
