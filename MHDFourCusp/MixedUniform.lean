import MHDFourCusp.MixedGrowth

/-!
# Uniform mixed estimates on the common graph

We now make the constants uniform in the mixed derivative, the component
and the family. The derivatives of the state are specified by its eight
coordinates. We give both first derivatives through order N. The label
derivative of the state thus has one more order than needed.
-/
set_option autoImplicit false
namespace MHDFourCusp.Mixed
open Set Filter Topology MHD MHD.PlaneEquations
open PlaneFlow (Below)
open PlaneRays (Background X α event)
open scoped ContDiff
noncomputable section

inductive Row
  | weak (j : Family)
  | amplitude
  | spacing
  | stateLabel (l : Slot)
  | stateTime (l : Slot)
  | amplitudeTime
  | spacingTime
  deriving Fintype

def Row.obs (i : Family) (U : Field) (x : Scalar) : Row → Scalar
  | .weak j => PlaneEquations.weak i U x j
  | .amplitude => PlaneEquations.amplitude i U x
  | .spacing => Interaction.spacing x
  | .stateLabel l => Commuted.L (fun z => pulled U x z l)
  | .stateTime l => time (fun z => pulled U x z l)
  | .amplitudeTime => time (PlaneEquations.amplitude i U x)
  | .spacingTime => time (Interaction.spacing x)

def Row.scale (p : ℕ) (ε : ℝ) : Row → ℝ
  | .weak _ | .stateTime _ => ε^p
  | .amplitude | .stateLabel _ | .spacingTime => ε
  | .amplitudeTime => ε^(p+1)
  | .spacing => 1

def Bounds (i : Family) (U : Field) (x : Scalar) (z : Point) (N p : ℕ) (C ε : ℝ) :=
  ∀ (r : Row) (q m : ℕ), q+m ≤ N →
    |part q m (Row.obs i U x r) z| ≤ C * Row.scale p ε r

theorem Bounds.mono {i : Family} {U : Field} {x : Scalar} {z : Point}
    {N p : ℕ} {C D ε : ℝ} (h : Bounds i U x z N p C ε) (he : 0 ≤ ε)
    (hd : C ≤ D) : Bounds i U x z N p D ε :=
  fun r q m hm => (h r q m hm).trans
    (mul_le_mul_of_nonneg_right hd (by cases r <;> simp only [Row.scale] <;> positivity))

variable {c : Parameters} {q m : ℕ}

theorem Cell.rows (h : Cell c q m) (r : Row) :
    Box q m (fun s : Site c => Row.scale s.p s.ε r)
      (fun s => Row.obs c.i s.U s.X r) := by
  obtain ⟨hJ,hv⟩ := h.reg.strong_time h.strong
  cases r with
  | weak j => exact h.reg.waves j
  | amplitude => exact h.amplitude
  | spacing => exact h.strong.J
  | stateLabel l => exact h.state_label (a := fun u => u l) (fun u _ => coord_smooth l u)
  | stateTime l => exact h.reg.state_time (a := fun u => u l) (fun u _ => coord_smooth l u)
  | amplitudeTime =>
    refine hv.mono ?_
    intro s
    rw [Row.scale,pow_succ',one_mul]
    exact le_rfl
  | spacingTime =>
    exact hJ.mono fun s => by rw [Row.scale,one_mul]

theorem finite_bound {ι : Type} [Fintype ι] {P : ι → ℝ → Prop}
    (has : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ P j C) (mono : ∀ j C D, C ≤ D → P j C → P j D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, P j C := by
  choose c hc h using has
  exact ⟨∑ j, c j,Finset.sum_nonneg (fun j _ => hc j),fun j =>
    mono _ _ _ (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ j)) (h j)⟩

theorem uniform (c : Parameters) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Site c, Bounds c.i s.U s.X (pt s) c.N s.p C s.ε := by
  let Test (j : Row × Fin (c.N+1)) (C : ℝ) :=
    ∀ s : Site c, ∀ m ≤ c.N-j.2.val,
      |part j.2.val m (Row.obs c.i s.U s.X j.1) (pt s)| ≤ C * Row.scale s.p s.ε j.1
  have has (j) : ∃ C : ℝ, 0 ≤ C ∧ Test j C := by
    have hj := Nat.le_of_lt_succ j.2.isLt
    have hx := (cell c (q := j.2.val) (m := c.N-j.2.val) (by omega)).rows j.1
    obtain ⟨C,hc,hb⟩ := hx.bound
    exact ⟨C,hc,fun s m hm => (hb s _ le_rfl).bound m hm⟩
  have mono (j C D) (hd : C ≤ D) (h : Test j C) : Test j D := by
    intro s m hm
    have he := s.pos
    exact (h s m hm).trans (mul_le_mul_of_nonneg_right hd (by
      cases j.1 <;> simp only [Row.scale] <;> positivity))
  obtain ⟨C,hc,hb⟩ := finite_bound has mono
  refine ⟨C,hc,fun s r q m hq => ?_⟩
  exact hb (r,⟨q,by omega⟩) s m (by dsimp; omega)


/-- Recover the mixed estimates along a full label interval, from the
same original three strip bounds at all its points. We also use this
lemma with p=1 on the short initial interval before separation. -/
theorem along (N : ℕ) {K : Set State} {B I L : ℝ}
    (hc : IsCompact K) (ho : K ⊆ oblique) (hb : 0 ≤ B) (hi : 0 ≤ I) (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Family) (T : ℝ → ℝ) (b : ℝ) (U : Field) (K' : Set State)
        (z : Point) (p : ℕ) (ε τ : ℝ),
      Background T U b K' → Below T z → 0 ≤ τ → τ ≤ z.1 → z.1-τ ≤ L/ε →
      1 ≤ p → 0 < ε → ε ≤ 1 →
      (∀ y ∈ Icc τ z.1, U (event U i z y) ∈ K) →
      (∀ y ∈ Icc τ z.1, WeakEstimate.RawStrip i U (X U i)
        (Bootstrap.q (α U) i (event U i z y)) N p B ε) →
      LabelEntry N I ε (amplitude i U (X U i)) (Interaction.spacing (X U i)) τ (α U i z) →
      Bounds i U (X U i) (Bootstrap.q (α U) i z) N p C ε := by
  let cfg := fun i => Parameters.mk i N K B I L hc ho hb hi hl
  have mono (i C D) (hd : C ≤ D)
      (h : ∀ s : Site (cfg i), Bounds (cfg i).i s.U s.X (pt s) (cfg i).N s.p C s.ε) :
      ∀ s : Site (cfg i), Bounds (cfg i).i s.U s.X (pt s) (cfg i).N s.p D s.ε :=
    fun s => (h s).mono s.pos.le hd
  obtain ⟨C,hC,hu⟩ := finite_bound (fun i => uniform (cfg i)) mono
  refine ⟨C,hC,?_⟩
  intro i T b U K' z p ε τ bg hz hτ ht hlen hp he he' state prior entry
  have sub : Icc τ z.1 ⊆ Icc 0 z.1 := Icc_subset_Icc_left hτ
  have below (y) (hy : y ∈ Icc τ z.1) := bg.event_below i hz (sub hy)
  have tr (y) (hy : y ∈ Icc τ z.1) := ((bg.velocity i).on_ray hz (sub hy)).2
  let s : Site (cfg i) := {
    U := U
    X := X U i
    b := b
    a := α U i z
    r := τ
    y := z.1
    t := z.1
    p := p
    ε := ε
    pos := he
    small := he'
    order := hp
    length := hlen
    here := right_mem_Icc.mpr ht
    sol := fun y hy => bg.physical _ (below y hy)
    ray := fun y hy =>
      ⟨(tr y hy).smooth.of_le (by decide),(tr y hy).near.mono fun _ h => h.speed⟩
    smoothU := fun y hy => bg.smooth _ (below y hy)
    smoothX := fun y hy => (tr y hy).near.mono fun _ h => h.smooth
    state := state
    prior := by
      intro y hy
      have eq : Bootstrap.q (α U) i (event U i z y) = (y,α U i z) :=
        Prod.ext rfl (bg.own_label i hz (sub hy))
      exact eq ▸ prior y hy
    entry := entry }
  exact hu i s

/-- Read off the data for the beginning of the next time interval. -/
theorem Bounds.next {i : Family} {U : Field} {x : Scalar} {z : Point}
    {N p : ℕ} {C ε : ℝ} (h : Bounds i U x z N p C ε) :
    LabelEntry N C ε (amplitude i U x) (Interaction.spacing x) z.1 z.2 := by
  constructor
  · intro k hk
    exact h .amplitude k 0 hk
  · intro k hk
    simpa only [part,Commuted.T_zero,Row.obs,Row.scale,mul_one] using h .spacing k 0 hk

end
end MHDFourCusp.Mixed
