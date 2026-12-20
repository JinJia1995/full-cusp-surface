import CoreWalls
import LevelStability

/-!
# Entry into the spectral region from a physical label root

The estimate for the value of the graph requires only the values and
first spatial derivatives of the physical fields. We apply the regular
comparison theorem at order zero to make this dependence explicit.
The comparison point is identified by uniqueness on the physical
fiber. In particular the estimate is available before constructing a
smooth inverse on the strip.
-/
namespace Cusp.Entry.RegularPair
open FromGraph Frame Chain StripNorm
noncomputable section

variable {I D : Type*} {ι κ E : Type} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {K N : ℕ} {u v : I → D → E} {φ ψ : I → D → ℝ}
  {q r : I → D → Q ι E} (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)

/-- Retain the same charts and compact coefficient sets, and use only
the first spatial derivatives in the comparison. -/
def zeroOrder : RegularPair e t a y b l A U₀ x 0 0 u v φ ψ q r where
  order := Nat.zero_le _
  label := w.label
  transverse := w.transverse
  actual := w.actual
  reference := w.reference
  hu := w.hu
  hv := w.hv
  hφ := w.hφ
  hψ := w.hψ
  hq := w.hq
  hr := w.hr
  L := w.L
  left := w.left
  right := w.right
  c := w.c
  positive := w.positive
  slope := w.slope
  along α ha := w.along α (by omega)
  stored α ha := w.stored α (by omega)
  P := w.P
  compact := w.compact
  physical := w.physical
  plane := w.plane
  hA := w.hA
  hD := w.hD
  B := w.B
  closed := w.closed
  here := w.here
  there := w.there
  den := w.den
  hR := w.hR

variable [DecidableEq κ]

set_option maxHeartbeats 1600000 in
theorem value_of_spatial :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, w.Safe i → ∀ η : ℝ,
    (∀ α : List κ, α.length ≤ 1 → t ∉ α →
      let p := graphMap e a l (φ i) (x i)
      ‖mixed e α (u i) p - mixed e α (v i) p‖ ≤ η) →
    ‖q i (x i) - r i (x i)‖ ≤ C * η := by
  let J := {i // w.Safe i}
  let err (i : J) (α : List κ) :=
    let p := graphMap e a l (φ i.val) (x i.val)
    ‖mixed e α (u i.val) p - mixed e α (v i.val) p‖
  have hn : [] ∈ Cell.spatialWords t 1 := Cell.mem_spatialWords.mpr ⟨by simp,by simp⟩
  let d (i : J) := (Cell.spatialWords t 1).sup' ⟨[],hn⟩ (err i)
  have base : SpatialInput e t a l (fun i : J => x i.val) d 0 0
      (fun i => u i.val) (fun i => v i.val) (fun i => φ i.val) := by
    intro α ha ht
    refine ⟨max 1 w.L,zero_le_one.trans (le_max_left _ _),?_⟩
    intro i
    refine ⟨(i.property.2 α (by omega) ht).trans (le_max_right _ _),
      fun _ => (i.property.1 α (by omega) ht).trans (le_max_right _ _),?_⟩
    have he : err i α ≤ d i := Finset.le_sup' (err i) (Cell.mem_spatialWords.mpr ⟨ha,ht⟩)
    exact he.trans ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)))
  obtain ⟨C,hC,est⟩ := w.restrict.zeroOrder.word_control base [] (by simp)
  refine ⟨C,hC,?_⟩
  intro i hi η small
  let j : J := ⟨i,hi⟩
  have pos : 0 ≤ d j := (norm_nonneg _).trans (Finset.le_sup' (err j) hn)
  have hd : d j ≤ η := Finset.sup'_le _ _ fun α hα =>
    small α (Cell.mem_spatialWords.mp hα).1 (Cell.mem_spatialWords.mp hα).2
  have he := est j
  rw [abs_of_nonneg pos] at he
  exact (norm_fst_le _).trans (he.trans (mul_le_mul_of_nonneg_left hd hC))

end
end Cusp.Entry.RegularPair

namespace Cusp.Reg
open Entry FromGraph Frame StripNorm Strip Chain Set Filter
open scoped ContDiff Topology
noncomputable section

variable {D I : Type*} {κ E ι : Type} [DecidableEq κ] [Fintype κ] [Fintype ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {e : κ → D} {t a : κ}
  {o : ℝ → D} {L : Point n →L[ℝ] D}
  {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {u v : I → D → E} {φ ψ : I → D → ℝ} {q r : I → D → Q ι E}
  {k : Fin (n+1)} {X : ℝ → Icc lo up → D}
  {w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r}
  {R : Region e t o L E K N w.L} {P : MovingRegion R k}

set_option maxHeartbeats 2000000 in
/-- At a single physical root, identify both graph values and locate
the actual physical position in the moving comparison cell. -/
theorem PhysicalMatch.root_pair {U V W : D → E} {τ m M p : ℝ} {T : Set (Icc lo up)}
    {r₀ : D → Q ι E} {Ψ : D → ℝ}
    (h : PhysicalMatch w P U V X τ T r₀ Ψ W m M)
    (hL : L (Pi.single k 1) = e a) (hx : ∀ s z, X s z = o s + L z.val)
    (smooth : ContDiff ℝ ∞ W) {z : Icc lo up} (hz : z ∈ T)
    (root : InnerRoot (branchLabel e a l b U₀ W (X τ z)) m M (l (X τ z)) p) :
    ∃ i, u i = U ∧ v i = V ∧
      (∃ d ∈ Icc (P.d.left τ) (P.d.right τ), o τ + L d = graphMap e a l (φ i) (x i)) ∧
      levelGraph e a y l b W (fun _ => p) (X τ z) = q i (x i) ∧ r₀ (X τ z) = r i (x i) := by
  obtain ⟨_,Φ₁,Ψ₁,Q₁,Q₀,cover,inside,hΨ,align⟩ := h
  obtain ⟨i,hi,hu,hv,hφ,hψ,hq,hr⟩ := cover z hz
  obtain ⟨W₀,d,D',ref,h₀,here,rel,other,left,right,rate⟩ := align z hz
  refine ⟨i,hu,hv,⟨sliceMap k (o τ) L l Φ₁ z.val,
    inside (mem_image_of_mem _ (mem_image_of_mem _ hz)),?_⟩,?_,?_⟩
  · rw [hi,hφ,hx]
    exact slice_graph hL z.val
  · have act := w.actual i
    have su := w.hu i
    have c₁ := w.hφ i
    rw [hi,hu,hφ,hq,hr] at act
    rw [hu] at su
    rw [hφ] at c₁
    have same := rel.germ smooth su
    have label : branchLabel e a l b U₀ W (X τ z) (Φ₁ (X τ z)) = l (X τ z) := by
      have pull : (Q₁ (X τ z)).1 = U (graphMap e a l Φ₁ (X τ z)) := act.physical.pull.eq_of_nhds
      change b.ℓ (W (graphMap e a l Φ₁ (X τ z)) - U₀) = l (X τ z)
      rw [same.eq_of_nhds,← pull,act.label.self_of_nhds]
    have eq := root.2.2 _ here label
    have jet : physicalJet e W (graphMap e a l Φ₁ (X τ z)) =
        physicalJet e U (graphMap e a l Φ₁ (X τ z)) := by
      unfold physicalJet directional
      rw [same.eq_of_nhds,same.fderiv_eq (𝕜 := ℝ)]
    rw [hi,hq,(act.entry_recover c₁ su).eq_of_nhds,← eq]
    exact congrArg (recover a y b) jet
  · have side := w.reference i
    have sv := w.hv i
    have c₂ := w.hψ i
    rw [hi,hv,hψ,hr] at side
    rw [hv] at sv
    rw [hψ] at c₂
    rw [hi,hr]
    exact (ref.overlap side hΨ c₂ h₀ sv (other.germ h₀ sv) left right rate).1.eq_of_nhds

variable [CompleteSpace E]

set_option maxHeartbeats 2600000 in
/-- The smallness threshold depends only on the comparison data and
the requested tolerance. Neither a graph nor a lower bound for its
spacing is needed to test the recovered value at the root. -/
theorem PhysicalMatch.spectral_entry
    (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
    {R : Region e t o L E K N w.L} (P : MovingRegion R k)
    (hL : L (Pi.single k 1) = e a) (hx : ∀ τ z, X τ z = o τ + L z.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R k U V →
    mass e t N R.lo R.up o L U V R.start ≤ δ^2 →
    ∀ τ T r₀ Ψ W m M, PhysicalMatch w P U V X τ T r₀ Ψ W m M →
    ContDiff ℝ ∞ W → ∀ z ∈ T, ∀ p, let x := X τ z
      InnerRoot (branchLabel e a l b U₀ W x) m M (l x) p →
      ‖levelGraph e a y l b W (fun _ => p) x - r₀ x‖ ≤ ε := by
  obtain ⟨C,hC,compare⟩ := w.value_of_spatial
  obtain ⟨B,hB,embed⟩ := cone_low_uniform (E := E) (P.d.widths le_rfl)
    L e t R.dir R.sys.spatial P.d.cell.normal R.order
  obtain ⟨G,ρ,hG,hρ,bound⟩ := R.sys.cone_comparison P.d P.speed R.order R.pos
  let η := ε/(1+C*B)
  have hη : 0 < η := div_pos hε (by positivity)
  have size : C*(B*η) ≤ ε := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hη.le).trans_eq
      (mul_div_cancel₀ ε (by positivity : (1+C*B) ≠ 0))
  obtain ⟨δ,hδ,small⟩ := shrink_small hG hρ hη
  obtain ⟨start,final⟩ := small 1 δ zero_le_one le_rfl hδ.le le_rfl
  rw [one_mul] at start
  rw [one_mul,one_mul] at final
  refine ⟨δ,hδ,?_⟩
  intro U V sol init τ T r₀ Ψ W m M h smooth z hz p
  dsimp only
  intro root
  obtain ⟨i,hu,hv,⟨d,hd,loc⟩,act,ref⟩ := h.root_pair hL hx smooth hz root
  obtain ⟨growth,good⟩ := bound U V sol.regular sol.sides (init.trans start) τ h.1
  have atp := good d hd
  have safe : w.Safe i := by
    constructor
    · intro α ha ht
      rw [← loc,hu]
      exact (atp.low α ha ht).trans R.size
    · intro α ha ht
      rw [← loc,hv]
      exact (atp.ref α (by omega) ht).trans R.size
  have hmass : P.d.movingMass N U V τ ≤ η^2 :=
    growth.trans ((mul_le_mul_of_nonneg_left init hG.le).trans final)
  have rt : Real.sqrt (P.d.movingMass N U V τ) ≤ η :=
    (Real.sqrt_le_sqrt hmass).trans_eq (Real.sqrt_sq hη.le)
  rw [act,ref]
  refine (compare i safe (B*η) ?_).trans size
  intro α ha ht
  dsimp only
  rw [← loc,hu,hv]
  have low := embed _ _ (P.d.nested h.1.2).1 (P.d.nested h.1.2).2
    (o τ) U V sol.regular.hu sol.regular.hv α (by omega) ht ⟨d,hd⟩
  exact low.trans (mul_le_mul_of_nonneg_left rt hB)

end
end Cusp.Reg
