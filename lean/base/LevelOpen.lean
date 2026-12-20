import LevelCell

/-!
# Opening a family of strictly bracketed fibers

The transverse representative and the fraction of the physical interval
vary in a fixed compact product. Strict inequalities on this product
persist in an open set of time and label parameters. The parameter set
itself need not be compact. Periodicity transfers the inequalities back
to every representative.
-/
namespace Cusp.FromGraph
open Set Filter Normal Chain
open scoped ContDiff Topology
noncomputable section

variable {D E ι κ Ω : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {a : κ} {l θ : D →L[ℝ] ℝ} {b : Symbols ι E}
  {U₀ : E} {u : D → E} {period : ι → D} {lo hi : D → ℝ}
  {K : Set (ℝ × ℝ)}

/-- A common transverse period preserves the physical derivative of the label. -/
theorem branch_slope_period (e : κ → D) (a : κ) (b : Symbols ι E)
    {v : D} (hl : l v = 0) (hu : Function.Periodic u v) (x : D) (r : ℝ) :
    branchSlope e a l b u (x+v) r = branchSlope e a l b u x r := by
  have eq : u = fun z => u (z+v) := funext fun z => (hu z).symm
  have hd := (congrArg (mixed e [a]) eq).trans (StripNorm.mixed_translate e [a] u v)
  unfold branchSlope
  rw [map_add,hl,add_zero,add_right_comm x v]
  exact congrArg b.ℓ (congrFun hd (x + (r-l x) • e a)).symm

variable [TopologicalSpace Ω] [CompactSpace Ω]

set_option maxHeartbeats 2000000 in
/-- All the tests are strict. The strict width follows from the two
endpoint inequalities and the order of the endpoints. -/
theorem bracket_open (X : ℝ × ℝ → Ω → D) (hX : Continuous (Function.uncurry X))
    (clock : ∀ i, θ (period i) = 0) (label : ∀ i, l (period i) = 0)
    (left : Continuous lo) (right : Continuous hi)
    (left_period : ∀ i, Function.Periodic lo (period i))
    (right_period : ∀ i, Function.Periodic hi (period i))
    (smooth : ContDiff ℝ ∞ u) (periodic : ∀ i, Function.Periodic u (period i))
    (cover : ∀ x, ∃ z v, x = X (θ x,l x) z + v ∧ θ v = 0 ∧ l v = 0 ∧
      Function.Periodic u v ∧ Function.Periodic lo v ∧ Function.Periodic hi v)
    (bounds : ∀ p ∈ K, ∀ z, let x := X p z
      lo x ≤ hi x ∧ branchLabel e a l b U₀ u x (lo x) < l x ∧
      l x < branchLabel e a l b U₀ u x (hi x))
    (slope : ∀ p ∈ K, ∀ z, let x := X p z
      ∀ r ∈ Icc (lo x) (hi x), 0 < branchSlope e a l b u x r) :
    ∃ B, K ⊆ B ∧ Bracket e a θ l b U₀ u period lo hi B := by
  let line := fun (x : D) (s : ℝ) => lo x + s*(hi x-lo x)
  let test := fun (x : D) (s : ℝ) => lo x < hi x ∧
    branchLabel e a l b U₀ u x (lo x) < l x ∧ l x < branchLabel e a l b U₀ u x (hi x) ∧
      0 < branchSlope e a l b u x (line x s)
  have hc (g : D → ℝ) (hg : Continuous g) :
      Continuous (fun x => branchLabel e a l b U₀ u x (g x)) := by
    have hm : Continuous (fun x => x + (g x - l x) • e a) :=
      continuous_id.add ((hg.sub l.continuous).smul continuous_const)
    exact b.ℓ.continuous.comp ((smooth.continuous.comp hm).sub continuous_const)
  have hline : Continuous (Function.uncurry line) :=
    (left.comp continuous_fst).add (continuous_snd.mul
      ((right.comp continuous_fst).sub (left.comp continuous_fst)))
  have hslope : Continuous (fun z : D × ℝ => branchSlope e a l b u z.1 (line z.1 z.2)) :=
    (branch_continuous smooth).comp (continuous_fst.prodMk hline)
  have ho : IsOpen {z : D × ℝ | test z.1 z.2} :=
    (isOpen_lt (left.comp continuous_fst) (right.comp continuous_fst)).inter
      ((isOpen_lt ((hc lo left).comp continuous_fst) (l.continuous.comp continuous_fst)).inter
        ((isOpen_lt (l.continuous.comp continuous_fst) ((hc hi right).comp continuous_fst)).inter
          (isOpen_lt continuous_const hslope)))
  let Y := fun w : (ℝ × ℝ) × (Ω × ℝ) => (X w.1 w.2.1,w.2.2)
  have hY : Continuous Y :=
    (hX.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  let B := {p | ∀ z ∈ (univ : Set Ω) ×ˢ Icc (0:ℝ) 1, test (X p z.1) z.2}
  have op : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    change ∀ᶠ q in 𝓝 p, ∀ z ∈ (univ : Set Ω) ×ˢ Icc (0:ℝ) 1, test (X q z.1) z.2
    apply (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro z hz
    exact (hY.tendsto (p,z)).eventually (ho.mem_nhds (hp z hz))
  have sub : K ⊆ B := by
    intro p hp z hz
    obtain ⟨ord,lt,gt⟩ := bounds p hp z.1
    have wide : lo (X p z.1) < hi (X p z.1) := by
      apply lt_of_le_of_ne ord
      intro he
      rw [he] at lt
      exact (not_lt_of_ge gt.le) lt
    refine ⟨wide,lt,gt,slope p hp z.1 (line (X p z.1) z.2) ?_⟩
    have h₁ := mul_nonneg hz.2.1 (sub_nonneg.mpr wide.le)
    have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr wide.le) hz.2.2
    refine ⟨le_add_of_nonneg_right h₁,?_⟩
    unfold line
    linarith only [h₂]
  have all (x : D) (hx : (θ x,l x) ∈ B) :
      lo x ≤ hi x ∧ branchLabel e a l b U₀ u x (lo x) < l x ∧
      l x < branchLabel e a l b U₀ u x (hi x) ∧
      ∀ r ∈ Icc (lo x) (hi x), 0 < branchSlope e a l b u x r := by
    obtain ⟨z,v,he,_,hl,hu,hlo,hhi⟩ := cover x
    let y := X (θ x,l x) z
    have htest (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : test y s :=
      hx (z,s) ⟨mem_univ _,hs⟩
    have trans (r : ℝ) : branchLabel e a l b U₀ u (y+v) r = branchLabel e a l b U₀ u y r := by
      unfold branchLabel
      rw [map_add,hl,add_zero,add_right_comm y v,hu]
    have hy : x = y+v := he
    rw [hy,hlo,hhi,trans,trans,map_add,hl,add_zero]
    obtain ⟨wide,h₁,h₂,_⟩ := htest 0 ⟨le_rfl,zero_le_one⟩
    refine ⟨wide.le,h₁,h₂,?_⟩
    intro r hr
    rw [branch_slope_period e a b hl hu]
    let s := (r-lo y)/(hi y-lo y)
    have hden := sub_pos.mpr wide
    have hs : s ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hr.1) hden.le,
        (div_le_one hden).mpr (sub_le_sub_right hr.2 _)⟩
    have eq : line y s = r := by
      unfold line s
      rw [div_mul_cancel₀ _ hden.ne',add_sub_cancel]
    rw [← eq]
    exact (htest s hs).2.2.2
  refine ⟨B,sub,op,clock,label,left,right,left_period,right_period,smooth,periodic,?_,?_⟩
  · intro x hx
    exact ⟨(all x hx).1,(all x hx).2.1,(all x hx).2.2.1⟩
  · exact fun x hx => (all x hx).2.2.2

/-- Direct interface for bounds on all physical representatives over K. -/
theorem bracket_open_of_slice (X : ℝ × ℝ → Ω → D) (hX : Continuous (Function.uncurry X))
    (clock : ∀ i, θ (period i) = 0) (label : ∀ i, l (period i) = 0)
    (left : Continuous lo) (right : Continuous hi)
    (left_period : ∀ i, Function.Periodic lo (period i))
    (right_period : ∀ i, Function.Periodic hi (period i))
    (smooth : ContDiff ℝ ∞ u) (periodic : ∀ i, Function.Periodic u (period i))
    (cover : ∀ x, ∃ z v, x = X (θ x,l x) z + v ∧ θ v = 0 ∧ l v = 0 ∧
      Function.Periodic u v ∧ Function.Periodic lo v ∧ Function.Periodic hi v)
    (coord : ∀ p z, (θ (X p z),l (X p z)) = p)
    (bounds : ∀ x, (θ x,l x) ∈ K → lo x ≤ hi x ∧ branchLabel e a l b U₀ u x (lo x) < l x ∧
      l x < branchLabel e a l b U₀ u x (hi x))
    (slope : ∀ x, (θ x,l x) ∈ K → ∀ r ∈ Icc (lo x) (hi x), 0 < branchSlope e a l b u x r) :
    ∃ B, K ⊆ B ∧ Bracket e a θ l b U₀ u period lo hi B := by
  apply bracket_open X hX clock label left right left_period right_period smooth periodic cover
  · intro p hp z
    exact bounds (X p z) (by rw [coord]; exact hp)
  · intro p hp z
    exact slope (X p z) (by rw [coord]; exact hp)

end
end Cusp.FromGraph
