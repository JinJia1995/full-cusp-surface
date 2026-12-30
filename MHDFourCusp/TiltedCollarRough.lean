import MHDFourCusp.TiltedCollarPacked
import MHDFourCusp.TiltedCollarSlice

/-!
# Physical side-strip estimates before choosing an amplitude

Take the uniform bound over all admissible marked chart points, not
over the points of one solution after fixing ε. The position itself
is deliberately absent; its translations disappear at positive order.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel)
open PressureRows (D Chart Eigen Args label)
open Ordinary (Bound SmoothJetBound)
open scoped ContDiff

variable {S E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : S → Chart} {z : S → Point} {ε : S → ℝ}
  {N : ℕ} {B : ℝ} {e : Eigen} {K : Set Args}

theorem Micro.position_word (h : Micro g z ε e N B)
    (α : Word) (ha : α.length ≤ N) (hp : 0 < α.length) :
    Bound (fun p => (ε p^8 * (ε p^17)^α.length) • jet α (g p).Φ (z p)) := by
  let x := fun p => (g p).graph (z p)
  let F := fun p (y : Point) => label y-label (x p)
  have linear : SmoothJetBound (fun _ : S => (0:Point)) N (fun _ => label) :=
    ⟨fun _ => label.contDiff.contDiffAt,fun β _ => ⟨‖jet β label 0‖,norm_nonneg _,fun _ => le_rfl⟩⟩
  have b : Scaled x (fun p => ε p^8) (fun p => ε p^17) N F := by
    apply ((h.amp 8).smul ((h.amp 17).smul linear)).germ
    intro p
    filter_upwards [] with y
    simp only [F,zoom,map_add,map_smul,add_sub_cancel_left]
  refine (scaled_composition b (fun _ => label.contDiff.contDiffAt.sub contDiffAt_const)
    h.slopes h.regular α ha).congr ?_
  intro p
  have eq : F p ∘ (g p).graph = fun y => (g p).Φ y-label (x p) := by
    funext y
    simp [F,Chart.graph,smul_eq_mul]
  rw [eq,Fiber.jet_sub_constant_of_pos _ _ _ hp]

private theorem unscale {a C : ℝ} {v : E} {n : ℕ} (ha : 0 < a)
    (b : ‖(a^8*(a^17)^n) • v‖ ≤ C) : ‖v‖ ≤ C / a^(17*n+8) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← pow_mul,mul_comm (a^8),
    ← pow_add,mul_comm] at b
  exact (le_div_iff₀ (by positivity)).mpr b

theorem Micro.rough (h : Micro g z ε e N B)
    (hK : IsCompact K) (he : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (harg : ∀ p, (g p).args (z p) ∈ K) :
    ∃ C ≥ (0:ℝ), ∀ p, ∀ α : Word, 0 < α.length → α.length ≤ N →
      ‖jet α (state (g p)) (z p)‖ ≤ C/ε p^(17*α.length+8) ∧
      ‖jet α (g p).Φ (z p)‖ ≤ C/ε p^(17*α.length+8) := by
  let W := (StripNorm.words Index N).filter (fun α => 0 < α.length)
  have mem (α : Word) : α ∈ W ↔ α.length ≤ N ∧ 0 < α.length := by
    simp only [W,Finset.mem_filter,StripNorm.mem_words]
  obtain ⟨C,hC,hs⟩ := Ordinary.Bound.uniform_finite W
    (fun α p => (ε p^8*(ε p^17)^α.length) • jet α (state (g p)) (z p))
    (fun α ha => h.packed_word hK he harg α ((mem α).mp ha).1)
  obtain ⟨D,hD,hd⟩ := Ordinary.Bound.uniform_finite W
    (fun α p => (ε p^8*(ε p^17)^α.length) • jet α (g p).Φ (z p))
    (fun α ha => h.position_word α ((mem α).mp ha).1 ((mem α).mp ha).2)
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro p α hp ha
  have hw := (mem α).mpr ⟨ha,hp⟩
  exact ⟨unscale (h.size p).1 ((hs α hw p).trans (le_max_left _ _)),
    unscale (h.size p).1 ((hd α hw p).trans (le_max_right _ _))⟩

/-- Pointwise hypotheses in original physical coordinates. -/
structure Sample (e : Eigen) (K : Set Args) (N : ℕ) (B a : ℝ) (q : Chart) (x : Point) : Prop where
  size : a ∈ Ioc (0:ℝ) 1
  row : q.e = e.scaled a
  regular : Smooth q x
  args : q.args x ∈ K
  first : ∀ i : Index, |D (Cartesian.e i) q.Φ x| ≤ B
  physical : ∀ α : Word, α.length ≤ N+1 → ‖jet α q.u (q.graph x)‖ ≤ B/a^(8*α.length)

theorem uniform_rough (hB : 0 ≤ B) (hK : IsCompact K)
    (he : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (a : ℝ) (q : Chart) (x : Point), Sample e K N B a q x →
      ∀ α : Word, 0 < α.length → α.length ≤ N →
      ‖jet α (state q) x‖ ≤ C/a^(17*α.length+8) ∧
      ‖jet α q.Φ x‖ ≤ C/a^(17*α.length+8) := by
  let I := {p : ℝ × Chart × Point // Sample e K N B p.1 p.2.1 p.2.2}
  have h : Micro (fun p : I => p.val.2.1) (fun p => p.val.2.2) (fun p => p.val.1) e N B :=
    ⟨fun p => p.property.size,fun p => p.property.row,fun p => p.property.regular,hB,
      fun p => p.property.first,fun p => p.property.physical⟩
  obtain ⟨C,hC,hb⟩ := h.rough hK he (fun p => p.property.args)
  exact ⟨C,hC,fun a q x p => hb ⟨(a,q,x),p⟩⟩

theorem uniform_side_ray (hB : 0 ≤ B) (hK : IsCompact K)
    (he : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w) (hN : 4 ≤ N) :
    ∃ C ≥ (0:ℝ), ∀ (a t₀ : ℝ) (q₀ c : Chart) (y : Strip.Point 2),
      c.e = q₀.e → c.u = q₀.u → c.Φ (atLabel t₀ y) = q₀.Φ (atLabel t₀ y) →
      (∀ t ∈ Icc t₀ (t₀+6*a^50), Sample e K (2*N) B a c (atLabel t y)) →
      SideRay q₀ c y N a t₀ C := by
  obtain ⟨C,hC,b⟩ := uniform_rough hB hK he (2*N)
  refine ⟨C,hC,?_⟩
  intro a t₀ q₀ c y row field start along
  refine ⟨row,field,start,fun t ht => (along t ht).regular,?_⟩
  intro t ht α hp ha
  exact b a c _ (along t ht) α (by omega) ha

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.uniform_rough
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.uniform_side_ray
