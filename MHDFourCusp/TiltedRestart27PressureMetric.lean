import MHDFourCusp.TiltedRestart27Modulus
import MHDFourCusp.TiltedRestart27Anchor

/-!
# Controlling time increments of every pressure label from one ray

The value of the velocity is needed only on the supporting label.
Every other label is reached by integrating the difference of the
spacings, which is a component of the same raw packed time word.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7100
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development Problem)
open PressureRows (Chart db)
open Divergence (dt)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart}
  {l b : Strip.Point 2} {t₀ C ε s t α β : ℝ} {w : Budget} {i : Family} {g : Icc l b → ℝ}

/-- The state, the spacing and the slopes on a common physical line. -/
def normalState (q : Chart) (F : Point → Point) (y : Icc l b) (s x : ℝ) :=
  state q (F (atLabel s (normalLabel y x)))

private theorem normal_derivative (s : ℝ) (y : Icc l b) (x : ℝ) :
    HasDerivAt (fun z => atLabel s (normalLabel y z)) db x := by
  have line : (fun z => atLabel s (normalLabel y z)) =
      fun z : ℝ => atLabel s (normalLabel y 0) + z • db := by
    funext z
    have shift : normalLabel y z =
        normalLabel y 0 + z • (Pi.single 0 1 : Strip.Point 2) := by
      funext j
      cases j using Fin.cases <;> simp [Pi.single_apply]
    rw [shift,atLabel,map_add,map_smul,Cartesian.spatial_single,← add_assoc]
    rfl
  rw [line]
  simpa only [one_smul] using
    ((hasDerivAt_id' x).smul_const db).const_add (atLabel s (normalLabel y 0))

theorem Trial.packed_distance (d : Trial u q₀ t₀ i ε g w)
    (price : ∀ s ∈ Ico 0 d.T, ∀ y : Icc l b, ∀ j : Index,
      ‖jet [j] (state d.q ∘ d.F) (atLabel s y)‖ ≤ w.B₀+2)
    (y : Icc l b) (hs : s ∈ Ico 0 d.T) (ht : t ∈ Ico 0 d.T)
    (ha : α ∈ Icc (l 0) (b 0)) (hb : β ∈ Icc (l 0) (b 0)) :
    ‖normalState d.q d.F y s α - normalState d.q d.F y t β‖ ≤
      (w.B₀+2)*(|s-t|+|α-β|) := by
  let Z := normalState d.q d.F y
  let f := state d.q ∘ d.F
  let a : Icc l b := ⟨_,normalLabel_mem y ha⟩
  have time (v) (hv : v ∈ Ico 0 d.T) :
      HasDerivAt (fun u => Z u α) (jet [none] f (atLabel v a)) v := by
    have hd : HasDerivAt (fun u => atLabel u a) dt v := by
      simpa only [one_smul] using ((hasDerivAt_id' v).smul_const dt).add_const (Cartesian.spatial 2 a)
    have comp := ((d.data v hv a).2.2.2.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v hd
    exact comp
  have move := (convex_Ico (𝕜 := ℝ) (0:ℝ) d.T).norm_image_sub_le_of_norm_deriv_le
    (f := fun u => Z u α) (fun v hv => (time v hv).differentiableAt)
    (fun v hv => by rw [(time v hv).deriv]; exact price v hv a none) ht hs
  have space (v) (hv : v ∈ Icc (l 0) (b 0)) :
      HasDerivAt (Z t) (jet [some 0] f (atLabel t (normalLabel y v))) v := by
    have sm := (d.data t ht ⟨_,normalLabel_mem y hv⟩).2.2.2.1.self_of_nhds
    have comp := (sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v (normal_derivative t y v)
    exact comp
  have slide := (convex_Icc (𝕜 := ℝ) (l 0) (b 0)).norm_image_sub_le_of_norm_deriv_le
    (f := Z t) (fun v hv => (space v hv).differentiableAt)
    (fun v hv => by
      rw [(space v hv).deriv]
      exact price t ht ⟨_,normalLabel_mem y hv⟩ (some 0)) hb ha
  rw [mul_add,← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact (norm_sub_le_norm_sub_add_norm_sub (Z s α) (Z t α) (Z t β)).trans (add_le_add move slide)

theorem Trial.position_distance (d : Trial u q₀ t₀ i ε g w) (y : Icc l b)
    (hs : s ∈ Ico 0 d.T) (ht : t ∈ Ico 0 d.T)
    (anchor : |d.q.Φ (d.F (atLabel s y)) - d.q.Φ (d.F (atLabel t y))| ≤ C*|s-t|)
    (price : ∀ v ∈ Icc (l 0) (b 0),
      ‖normalState d.q d.F y s v - normalState d.q d.F y t v‖ ≤ (w.B₀+2)*|s-t|)
    (ha : α ∈ Icc (l 0) (b 0)) :
    |normalPosition d.q d.F y s α - normalPosition d.q d.F y t α| ≤
      (C + (w.B₀+2)*(w.C 0-w.A 0))*|s-t| := by
  let X := normalPosition d.q d.F y
  let J := normalSpacing d.q d.F y
  let diff := fun v => X s v - X t v
  have der (v) (hv : v ∈ Icc (l 0) (b 0)) : HasDerivAt diff (J s v-J t v) v :=
    (d.normalPosition_deriv y hs hv).sub (d.normalPosition_deriv y ht hv)
  have bound (v) (hv : v ∈ Icc (l 0) (b 0)) : ‖deriv diff v‖ ≤ (w.B₀+2)*|s-t| := by
    rw [(der v hv).deriv]
    let Z := normalState d.q d.F y s v - normalState d.q d.F y t v
    exact (norm_fst_le Z.2.1).trans ((norm_fst_le Z.2).trans ((norm_snd_le Z).trans (price v hv)))
  have hy : y.val 0 ∈ Icc (l 0) (b 0) := ⟨y.property.1 0,y.property.2 0⟩
  have move := (convex_Icc (𝕜 := ℝ) (l 0) (b 0)).norm_image_sub_le_of_norm_deriv_le
    (f := diff) (fun v hv => (der v hv).differentiableAt) bound hy ha
  have start : ‖diff (y.val 0)‖ ≤ C*|s-t| := by
    simpa only [diff,X,normalPosition,normalLabel_self,Real.norm_eq_abs] using anchor
  have size : ‖α-y.val 0‖ ≤ w.C 0-w.A 0 := by
    have ma : α ∈ Icc (w.A 0) (w.C 0) := by
      have p := d.sub (normalLabel_mem y ha)
      exact ⟨p.1 0,p.2 0⟩
    have my := d.sub y.property
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [ma.1,ma.2,my.1 0,my.2 0]
  have hB := w.hB
  have price' := move.trans (mul_le_mul_of_nonneg_left size
    (by positivity : 0 ≤ (w.B₀+2)*|s-t|))
  change |diff α| ≤ _
  rw [← Real.norm_eq_abs]
  linarith only [start,price',(norm_sub_norm_le (diff α) (diff (y.val 0)))]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Trial.position_distance
