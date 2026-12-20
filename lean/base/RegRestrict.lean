import PhysicalBox

/-!
# Selecting the regular points used by the entrance and collar estimates

Only the comparisons actually used on the slices need to satisfy the
bounds on the two physical fields. Restriction keeps the original
constants, the compact coefficient regions and both charts.
-/
namespace Cusp.Entry.RegularPair
open FromGraph Frame Chain
noncomputable section

variable {I D : Type*} {ι κ E : Type} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {K N : ℕ} {u v : I → D → E} {φ ψ : I → D → ℝ}
  {q r : I → D → Q ι E} (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)

def Safe (i : I) : Prop :=
  (∀ α : List κ, α.length ≤ K+1 → t ∉ α →
    ‖mixed e α (u i) (graphMap e a l (φ i) (x i))‖ ≤ w.L) ∧
  (∀ α : List κ, α.length ≤ N+1 → t ∉ α →
    ‖mixed e α (v i) (graphMap e a l (φ i) (x i))‖ ≤ w.L)

def restrict :
    RegularPair e t a y b l A U₀ (fun i : {j // w.Safe j} => x i.val) K N
      (fun i => u i.val) (fun i => v i.val) (fun i => φ i.val) (fun i => ψ i.val)
      (fun i => q i.val) (fun i => r i.val) where
  order := w.order
  label := w.label
  transverse := w.transverse
  actual i := w.actual i.val
  reference i := w.reference i.val
  hu i := w.hu i.val
  hv i := w.hv i.val
  hφ i := w.hφ i.val
  hψ i := w.hψ i.val
  hq i := w.hq i.val
  hr i := w.hr i.val
  L := w.L
  left i := w.left i.val
  right i := w.right i.val
  c := w.c
  positive := w.positive
  slope i := w.slope i.val
  along α ha ht i := w.along α ha ht i.val
  stored α ha ht i := w.stored α ha ht i.val
  P := w.P
  compact := w.compact
  physical i := w.physical i.val
  plane i := w.plane i.val
  hA := w.hA
  hD := w.hD
  B := w.B
  closed := w.closed
  here i := w.here i.val
  there i := w.there i.val
  den := w.den
  hR := w.hR

end
end Cusp.Entry.RegularPair
