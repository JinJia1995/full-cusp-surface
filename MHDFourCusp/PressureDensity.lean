import MHDFourCusp.PressureNext
import CoreRecovery

/-!
# What the pressure energy measures

The pressure columns obey the label constraints at every order. Apply
the algebraic comparison of the upstream strip norm to a single
solution, including a plane reference with nonzero residual V.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (UniformTest testedCost topWords lowPower)
open scoped ContDiff
open Cusp.Equivalence (Compare)
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

/-- V and W carry J. At the last order the slopes also carry the
inverse spacing. The common word weight is applied later. -/
def raw (q : Chart) (N : ℕ) (α : Word) (x : Point) :=
  StripNorm.density N α.length (q.J x) (jet α (state q) x) (jet α q.Φ x)

def measured (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (α : Word) (x : Point) :=
  Value.density q α x + Geometry.current q α .t x +
    if α.length = N then Top.current q α .t x
    else (graph q cut ν).current (field q α) .t x

def direct (b : Box) (q : Chart) (N : ℕ) (t : ℝ) :=
  weighted b q (positive N) (fun α => b.mass (raw q N α)) t

def constant (M H : ℝ) := 2 * testedCost M H

theorem constant_one (g : UniformTest (symbols q.e) Top.form K M H) :
    1 ≤ constant M H :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (StripNorm.testedCost_one g.major g.metric)

theorem raw_pos (hs : Smooth q x) (N : ℕ) (α : Word) : 0 ≤ raw q N α x :=
  (StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hs.valid.positive.le)

theorem raw_controls (hs : Smooth q x) (hj : q.J x ≤ 1) (N : ℕ) (α : Word) :
    q.J x * ‖jet α (state q) x‖ ^ 2 ≤ raw q N α x :=
  StripNorm.full_sq _ _ hs.valid.positive.le hj

theorem raw_cont (hs : Smooth q x) (N : ℕ) (α : Word) : ContinuousAt (raw q N α) x := by
  have hu := (jet_smooth hs.packed α).continuousAt
  have hp := (jet_smooth hs.graph α).continuousAt
  have hj : ContinuousAt q.J x := hs.frame.J.continuousAt
  have hk := hu.snd.fst.snd
  have hw := hu.snd.snd.snd
  have ck : ContinuousAt (fun z => Equivalence.sq (jet α (state q) z).2.1.2) x := by
    simp only [Equivalence.sq,Fin.sum_univ_two]
    exact (((continuous_apply 0).continuousAt.comp hk).norm.pow 2).add
      (((continuous_apply 1).continuousAt.comp hk).norm.pow 2)
  have cw : ContinuousAt (fun z => Equivalence.sq (jet α (state q) z).2.2.2) x := by
    simp only [Equivalence.sq,Fin.sum_univ_two]
    exact (((continuous_apply 0).continuousAt.comp hw).norm.pow 2).add
      (((continuous_apply 1).continuousAt.comp hw).norm.pow 2)
  refine (((((hu.fst.norm.pow 2).add (hp.pow 2)).add (hu.snd.fst.fst.pow 2)).add ck).add
    (hj.mul ((hu.snd.snd.fst.norm.pow 2).add cw))).add ?_
  by_cases he : α.length = N
  · simp only [he,if_true]
    exact ck.div hj hs.valid.positive.ne'
  · simp only [if_neg he]
    exact continuousAt_const

private theorem half_compare {a b : ℝ} (h : 1/2 * b ≤ a ∧ a ≤ 3/2 * b) :
    Compare 2 a b :=
  ⟨by norm_num, by linarith only [h.1,h.2], by linarith only [h.1]⟩

private theorem self_compare {a : ℝ} (h : 0 ≤ a) : Compare 2 a a :=
  ⟨by norm_num,by linarith, by linarith⟩

private theorem uniform_compare {m : Normal.Symbols (Fin 2) State}
    {S : Q → LocalEnergy.Form State} (g : UniformTest m S K M H) {z : Q} (hk : z ∈ K)
    (N n : ℕ) (w : Q) (p : ℝ)
    (hJ : 0 < (m.coeff z).J) (h₁ : (m.coeff z).J ≤ 1)
    (hr : (m.coeff z).ℓ (m.coeff z).R = 1)
    (hv : (m.coeff z).ℓ (m.coeff z).V = 0)
    (hv' : (m.coeff z).ℓ w.2.2.1 = 0)
    (hw : ∀ j, (m.coeff z).ℓ (w.2.2.2 j) = 0)
    (hi : ∀ i, (m.coeff z).ℓ ((m.coeff z).Ri i) = 0) :
    Compare (testedCost M H) (StripNorm.testedDensity N n (m.coeff z) (S z) 0 w p)
      (StripNorm.density N n (m.coeff z).J w p) := by
  obtain ⟨a,ha,hb⟩ := g.estimates
  obtain ⟨hb',hl⟩ := hb _ hk hJ.le h₁
  refine StripNorm.tested_compare N n w p hb' ha hl hJ h₁ hr hv hv' hw hi
    (g.slopes _ hk) (g.form _ hk) ?_
  apply StripNorm.test_range
  intro v
  rw [zero_mul,abs_zero]
  exact div_nonneg (StripNorm.form_nonneg (g.form _ hk) v) (by norm_num)

theorem test_raw (hs : Smooth q x) (hj : q.J x ≤ 1)
    (g : UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
    (N : ℕ) (α : Word)
    : Compare (testedCost M H)
      (StripNorm.testedDensity N α.length (Top.c q x) (Top.A q x) 0
        (jet α (state q) x) (jet α q.Φ x)) (raw q N α x) := by
  exact uniform_compare g hk N α.length (jet α (state q) x) (jet α q.Φ x)
    hs.valid.positive hj hs.valid.base.normalized hs.valid.base.residual
    (hs.gauge_V α) (hs.gauge_W α) (fun i => (hs.valid.slope i).1)

theorem at_point (hs : Smooth q x) (hj : q.J x ≤ 1)
    (g : UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
    (N : ℕ) (α : Word)
    (hc : let v := field q α
          let f := graph q cut ν
          1/2 * f.reference v x ≤ f.current v .t x ∧
            f.current v .t x ≤ 3/2 * f.reference v x) :
    Compare (constant M H) (measured q cut ν N α x) (raw q N α x) := by
  refine Compare.trans (K := 2) ?_ (test_raw hs hj g hk N α)
  let w := jet α (state q) x
  let p := jet α q.Φ x
  have hu : jet α q.U x = w.1 :=
    jet_linear hs.packed (ContinuousLinearMap.fst ℝ State
      ((ℝ × PressureRows.Slopes) × State × (Fin 2 → State))) α
  have hv : ‖w.1‖^2 + p^2 = Value.density q α x := by
    rw [Value.density,hu,Real.norm_eq_abs,sq_abs]
  unfold measured StripNorm.testedDensity
  rw [hv]
  have hn : 0 ≤ Value.density q α x + Geometry.current q α .t x :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hs.geo_nonneg α)
  by_cases he : α.length = N
  · rw [if_pos he,Top.density]
    simp only [StripNorm.testVector, StripNorm.transverseColumns, if_pos he]
    have hn' : 0 ≤ q.J x * Top.normSq q α x :=
      mul_nonneg hs.valid.positive.le (add_nonneg
        (ConeSpeed.metric_nonneg hs.valid.ambient _)
        (Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg hs.valid.ambient _))
    exact (self_compare hn').add_left hn
  · simp only [StripNorm.testVector, StripNorm.transverseColumns, if_neg he, zero_smul, sub_zero]
    let f := graph q cut ν
    have ht' : Compare 2 (f.current (field q α) .t x) (f.reference (field q α) x) := by
      change 1/2 * f.reference (field q α) x ≤ f.current (field q α) .t x ∧
        f.current (field q α) .t x ≤ 3/2 * f.reference (field q α) x at hc
      exact half_compare hc
    exact ht'.add_left hn

theorem mass_compare {f g : Point → ℝ} {C : ℝ}
    (hf : b.Joint f) (hg : b.Joint g) (hC : 1 ≤ C)
    (hc : b.On (fun x => Compare C (f x) (g x))) (ht : t ∈ Icc b.start b.stop) :
    Compare C (b.mass f t) (b.mass g t) := by
  have hu := hf.mass_le (hg.const_mul C) (fun s hs z hz => (hc s hs z hz).forward) ht
  have hl := hg.mass_le (hf.const_mul C) (fun s hs z hz => (hc s hs z hz).reverse) ht
  rw [b.mass_const_mul] at hu hl
  exact ⟨hC,hu,hl⟩

theorem top_weight (b : Box) (q : Chart) (ha : α ∈ topWords Index N) (t : ℝ) :
    w b q α t = Top.weight b q N α t := by
  unfold w lowPower
  rw [StripNorm.mem_topWords.mp ha]
  rfl

theorem below (ha : α ∈ lower N) : α.length < N :=
  StripNorm.mem_lowWords.mp (Finset.mem_of_mem_erase ha)

theorem separate (N : ℕ) : Disjoint (lower N) (topWords Index N) :=
  Finset.disjoint_left.mpr fun _ hl ht => (below hl).ne (StripNorm.mem_topWords.mp ht)

variable (h : Tube b q cut u r R D c₀)
include h

theorem raw_joint (N : ℕ) (α : Word) : b.Joint (raw q N α) :=
  Box.Joint.of_at (fun s hs z hz => raw_cont (h.smooth s hs z hz) N α)

theorem measured_joint (ν : ℝ) (N : ℕ) (α : Word) :
    b.Joint (measured q cut ν N α) := by
  refine (((h.values α).joint .t).add ((h.geometric α).joint .t)).add ?_
  by_cases hn : α.length = N
  · simpa only [if_pos hn] using (show b.Joint (Top.current q α .t) from (h.top_current α).joint .t)
  · simp only [if_neg hn]
    exact ((h.column α).strip ν).regular.joint .t

theorem mass_measured (ν : ℝ) (N : ℕ) (α : Word) (ht : t ∈ Icc b.start b.stop) :
    b.mass (measured q cut ν N α) t = first b q α t +
      if α.length = N then Top.energy b q α t else wave b q cut ν α t := by
  have hv : b.Joint (Value.density q α) := (h.values α).joint .t
  have hg := (h.geometric α).joint .t
  unfold measured first
  by_cases hn : α.length = N
  · simp only [if_pos hn]
    rw [(hv.add hg).mass_add ((h.top_current α).joint .t) ht,hv.mass_add hg ht]
    rfl
  · simp only [if_neg hn]
    rw [(hv.add hg).mass_add (((h.column α).strip ν).regular.joint .t) ht,hv.mass_add hg ht]
    rfl

theorem energy_identity (ν : ℝ) (N : ℕ) (ht : t ∈ Icc b.start b.stop) :
    energy b q cut ν N t =
      weighted b q (positive N) (fun α => b.mass (measured q cut ν N α)) t := by
  unfold energy weighted
  simp only [mass_measured h ν N _ ht,mul_add,Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  rw [positive,Finset.sum_union (separate N)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro α ha
    rw [if_neg (below ha).ne]
  · intro α ha
    rw [if_pos (StripNorm.mem_topWords.mp ha)]
    exact congrArg (· * _) (top_weight b q ha t).symm

theorem compare (a : Bounds b q cut ν δ c L)
    (g : UniformTest (symbols q.e) Top.form K M H)
    (hk : b.On (fun x => state q x ∈ K)) (N : ℕ) (ht : t ∈ Icc b.start b.stop) :
    Compare (constant M H) (energy b q cut ν N t) (direct b q N t) := by
  rw [energy_identity h ν N ht]
  refine Compare.finset_sum (constant_one g) ?_
  intro α _
  refine Compare.scale (mass_compare (measured_joint h ν N α) (raw_joint h N α)
    (constant_one g) ?_ ht) (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le
  exact fun s hs z hz => at_point (h.smooth s hs z hz) (h.upper s hs z hz) g
    (hk s hs z hz) N α ((h.column α).comparison a s hs z hz)

theorem term_le (ht : t ∈ Icc b.start b.stop) (ha : α ∈ positive N) :
    w b q α t * b.mass (raw q N α) t ≤ direct b q N t :=
  Finset.single_le_sum (f := fun β => w b q β t * b.mass (raw q N β) t)
    (fun β _ => mul_nonneg (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le
      (Box.mass_nonneg (fun s hs z hz => raw_pos (h.smooth s hs z hz) N β) ht)) ha

omit h in
/-- The same constant suffices on every regular strip, for all orders
and all multipliers satisfying the lower energy bounds. -/
theorem coercive {e : PressureRows.Eigen} {i : Family} {d : ℝ}
    (he : e.Magnetosonic i u d) (hu : u ∈ oblique) :
    ∃ r > (0:ℝ), ∀ R : ℝ, ∃ C ≥ (1:ℝ),
      ∀ {q : Chart} {b : Box} {cut : ℝ → ℝ} {D c₀ ν δ c L : ℝ},
      q.e = e → Tube b q cut u r R D c₀ → Bounds b q cut ν δ c L →
      ∀ N t, t ∈ Icc b.start b.stop →
        Compare C (energy b q cut ν N t) (direct b q N t) := by
  obtain ⟨r,hr,pack⟩ := Top.compact he hu
  refine ⟨r,hr,fun R => ?_⟩
  obtain ⟨K,W,_,_,incl,M,H,g⟩ := pack R
  refine ⟨constant M H,one_le_mul_of_one_le_of_one_le (by norm_num)
    (StripNorm.testedCost_one g.major g.metric),?_⟩
  intro q b cut D c₀ ν δ c L hq ht a N t hT
  subst e
  exact compare ht a g (fun s hs z hz => incl (ht.close s hs z hz) (ht.bounded s hs z hz)) N hT

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
