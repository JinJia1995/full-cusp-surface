import FullCuspAngles

/-!
# Linear bounds through order eight for the whole contact surface

Differentiate the two stationary equations once and solve for the time
and label derivatives. Subsequent differentiations involve traces of
ambient derivatives. A trace with a transverse letter is small already
at order zero. Each derivative of any trace adds a transverse letter
or multiplies by a derivative of the time or the critical label. This
keeps one factor of the physical perturbation size in every term.

All costs below are functions of the two lower bounds and the uniform
jet constants alone. None involve derivatives of a choice of clocks.
-/
namespace Cusp.FullSine
open Set FullCover FullLeaves FullAtlas FullAtlas.Cuts Chain
open scoped Topology ContDiff
noncomputable section

namespace Surface

def timeCost (μ B : ℝ) (n : ℕ) := 2^n*B*Bounds.invCost μ B n

def labelCost (μ B : ℝ) (n : ℕ) :=
  2^n*(2^n*timeCost μ B n*B+B)*Bounds.invCost μ B n

def derivativeCost (μ B : ℝ) (n : ℕ) :=
  2^n*timeCost μ B n*B + 2^n*labelCost μ B n*B + B

def cost (μ B : ℝ) : ℕ → ℝ
  | 0 => B
  | n+1 => derivativeCost μ (cost μ B n) n

variable {μ B : ℝ}

theorem time_nonneg (hμ : 0 < μ) (hb : 0 ≤ B) (n : ℕ) : 0 ≤ timeCost μ B n := by
  have hi := Bounds.invCost_nonneg hμ hb n
  unfold timeCost
  positivity

theorem label_nonneg (hμ : 0 < μ) (hb : 0 ≤ B) (n : ℕ) : 0 ≤ labelCost μ B n := by
  have hi := Bounds.invCost_nonneg hμ hb n
  have ht := time_nonneg hμ hb n
  unfold labelCost
  positivity

theorem derivative_ge (hμ : 0 < μ) (hb : 0 ≤ B) (n : ℕ) : B ≤ derivativeCost μ B n := by
  have ht := time_nonneg hμ hb n
  have ha := label_nonneg hμ hb n
  exact le_add_of_nonneg_left (by positivity)

theorem cost_nonneg (hμ : 0 < μ) (hb : 0 ≤ B) (n : ℕ) : 0 ≤ cost μ B n := by
  induction n with
  | zero => exact hb
  | succ n ih => exact ih.trans (derivative_ge hμ ih n)

def total (μ B : ℝ) (n : ℕ) :=
  timeCost μ (cost μ B n) n + labelCost μ (cost μ B n) n +
    derivativeCost μ (cost μ B n) n

theorem total_nonneg (hμ : 0 < μ) (hb : 0 ≤ B) (n : ℕ) : 0 ≤ total μ B n :=
  have hc := cost_nonneg hμ hb n
  add_nonneg (add_nonneg (time_nonneg hμ hc n) (label_nonneg hμ hc n))
    (hc.trans (derivative_ge hμ hc n))

end Surface
open Surface

def surfaceCost (μ B : ℝ) := total μ B 7

theorem surfaceCost_nonneg {μ B : ℝ} (hμ : 0 < μ) (hb : 0 ≤ B) :
    0 ≤ surfaceCost μ B := total_nonneg hμ hb 7

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} {G : Geometry g} {h : PlaneControl G}
  {f p : ι → X → ℝ} {B C K M ε R : ℝ} {n : ℕ}

def TraceBounds (v : g.Covered) (p : ι → X → ℝ) (n : ℕ) (R ε : ℝ) : Prop :=
  ∀ α : List Letter, α.length + n ≤ 9 →
    Bounds n R (tr v p α) ∧
    ((∃ j : Fin 2, some j.succ ∈ α) → Bounds n (R*ε) (tr v p α))

private theorem horizontal_basis (v : g.Covered) (p : ι → X → ℝ)
    (α : List Letter) (j : Fin 2) (y : Angles) :
    horizontal v p α (basis j) y = tr v p (α ++ [some j.succ]) y := by
  fin_cases j <;> simp [horizontal,basis,Pi.single_apply]

namespace Tests
variable (d : Tests h f K M) (v : g.Covered) (clock : ∀ i, ContDiff ℝ 1 (g.H i))

private theorem lower : 0 < min G.a G.k := lt_min G.slow G.convex

include d clock

theorem time_bound (jets : Jet g f 12 B) (hn : n ≤ 7)
    (tj : TraceBounds v f n R ε) (j : Fin 2) :
    Bounds n (timeCost (min G.a G.k) R n*ε) (directional basis j (T v)) := by
  have denom (y) : min G.a G.k ≤ |tr v f [none] y| := by
    rw [abs_of_neg (d.time_neg v y)]
    exact (min_le_left _ _).trans (le_neg.mpr (d.time_upper v y))
  have num := (tj [some j.succ] (by simp;omega)).2 ⟨j,by simp⟩
  have den := (tj [none] (by simp;omega)).1
  have eq : directional basis j (T v) = fun y => -tr v f [some j.succ] y /
      tr v f [none] y := by
    ext y
    rw [directional,d.time_formula v clock jets (by decide),horizontal_basis]
    rfl
  rw [eq]
  exact num.quotient_bound den lower denom

theorem label_bound (jets : Jet g f 12 B) (hn : n ≤ 7)
    (tj : TraceBounds v f n R ε) (j : Fin 2) :
    Bounds n (labelCost (min G.a G.k) R n*ε) (directional basis j (chart v).center) := by
  have denom (y) : min G.a G.k ≤ |tr v f [some 0,some 0] y| :=
    (min_le_right _ _).trans ((d.label_lower v y).trans (le_abs_self _))
  have mul := (d.time_bound v clock jets hn tj j).smul_bound
    (tj [some 0,none] (by simp;omega)).1
  have num := mul.sum_bound ((tj [some 0,some j.succ] (by simp;omega)).2 ⟨j,by simp⟩)
  have den := (tj [some 0,some 0] (by simp;omega)).1
  have eq : directional basis j (chart v).center = fun y =>
      -(directional basis j (T v) y * tr v f [some 0,none] y +
        tr v f [some 0,some j.succ] y) / tr v f [some 0,some 0] y := by
    ext y
    rw [directional,d.center_formula v clock jets (by decide),horizontal_basis]
    rfl
  rw [eq]
  exact num.quotient_bound den lower denom

theorem derivative_bound (jets : Jet g f 12 B) (data : Jet g p 12 C)
    (comm : Common g p) (hn : n ≤ 7)
    (tj : TraceBounds v f n R ε) (tp : TraceBounds v p n R ε)
    (α : List Letter) (hw : α.length + (n+1) ≤ 9) (j : Fin 2) :
    Bounds n (derivativeCost (min G.a G.k) R n*ε) (directional basis j (tr v p α)) := by
  have dt := (d.time_bound v clock jets hn tj j).smul_bound
    (tp (α++[none]) (by simp;omega)).1
  have da := (d.label_bound v clock jets hn tj j).smul_bound
    (tp (α++[some 0]) (by simp;omega)).1
  have dy := (tp (α++[some j.succ]) (by simp;omega)).2 ⟨j,by simp⟩
  have eq : directional basis j (tr v p α) = fun y =>
      directional basis j (T v) y * tr v p (α++[none]) y +
      directional basis j (chart v).center y * tr v p (α++[some 0]) y +
        tr v p (α++[some j.succ]) y := by
    ext y
    rw [directional,d.trace_formula v clock data comm (by omega),horizontal_basis]
    rfl
  rw [eq]
  exact (dt.sum_bound da).sum_bound dy

theorem trace_step (jets : Jet g f 12 B) (data : Jet g p 12 C)
    (comm : Common g p) (hn : n ≤ 7)
    (he : 0 ≤ ε) (small : ε ≤ 1) (hr : 0 ≤ R)
    (tj : TraceBounds v f n R ε) (tp : TraceBounds v p n R ε) :
    TraceBounds v p (n+1) (derivativeCost (min G.a G.k) R n) ε := by
  intro α hw
  have reg := d.trace_diff v clock data comm (α := α) (by omega)
  have rate := d.derivative_bound v clock jets data comm hn tj tp α hw
  have prev := tp α (by omega)
  have inc := derivative_ge (lower (G := G)) hr n
  constructor
  · exact Bounds.assemble (fun y => (prev.1.value y).trans inc) reg
      (fun j => (rate j).relax (mul_le_of_le_one_right (hr.trans inc) small))
  · intro ang
    exact Bounds.assemble (fun y =>
      ((prev.2 ang).value y).trans (mul_le_mul_of_nonneg_right inc he)) reg rate

omit d clock in
theorem trace_start (data : Jet g p 12 B) (hB : B ≤ R)
    (angular : ∀ y, ∀ α : List Letter, α.length ≤ 9 → (∃ j : Fin 2, some j.succ ∈ α) →
      |tr v p α y| ≤ R*ε) :
    TraceBounds v p 0 R ε := by
  intro α hw
  refine ⟨Bounds.zero ?_,fun ang => Bounds.zero (fun y => angular y α hw ang)⟩
  intro y
  have live := cap_mem g (pick v y) y
  have mem : (chart v).center y ∈ Ioo (-g.R) g.R := (chart v).inside y
  exact ((data _ _ _ live _ mem).2 α (by omega)).trans hB

theorem trace_bounds (jets : Jet g f 12 B) (position : Jet g p 12 C)
    (comm : Common g p) (he : 0 ≤ ε) (small : ε ≤ 1) (hr : 0 ≤ R)
    (startJ : TraceBounds v f 0 R ε) (startP : TraceBounds v p 0 R ε)
    (hn : n ≤ 8) :
    TraceBounds v f n (Surface.cost (min G.a G.k) R n) ε ∧
    TraceBounds v p n (Surface.cost (min G.a G.k) R n) ε := by
  induction n with
  | zero => exact ⟨startJ,startP⟩
  | succ n ih =>
    obtain ⟨tj,tp⟩ := ih (by omega)
    have hc := cost_nonneg (lower (G := G)) hr n
    exact ⟨d.trace_step (n := n) v clock jets jets d.common (by omega) he small hc tj tj,
      d.trace_step (n := n) v clock jets position comm (by omega) he small hc tj tp⟩

private theorem positive_order (jets : Jet g f 12 B) (position : Jet g p 12 C)
    (eq : ∀ i y, ∀ t ∈ Icc g.b (g.H i y), ∀ x ∈ Ioo (-g.R) g.R,
      p i (t,y,x) = g.P i 0 t y x)
    (he : 0 ≤ ε) (small : ε ≤ 1) (hr : 0 ≤ R)
    (startJ : TraceBounds v f 0 R ε) (startP : TraceBounds v p 0 R ε)
    (hn : n ≤ 7) (β : List (Fin 2)) (hne : β ≠ []) (hw : β.length ≤ n+1) (y : Angles) :
    |mixed basis β (T v) y| + |mixed basis β (chart v).center y| +
      |mixed basis β (chart v).location y| ≤ total (min G.a G.k) R n * ε := by
  have comm := common_pos g (k := 0) (by decide) eq
  obtain ⟨tj,tp⟩ := d.trace_bounds (n := n) v clock jets position comm he small hr
    startJ startP (by omega)
  cases β with
  | nil => exact (hne rfl).elim
  | cons j β =>
    have hl : β.length ≤ n := Nat.le_of_succ_le_succ hw
    have dt := (d.time_bound v clock jets hn tj j).size β hl y
    have da := (d.label_bound v clock jets hn tj j).size β hl y
    have dx := (d.derivative_bound v clock jets position comm hn tj tp [] (by simp;omega)
      j).size β hl y
    rw [location_trace v eq,total,add_mul,add_mul]
    exact add_le_add (add_le_add dt da) dx

/-- Quantitative estimate on every nonempty ordered word. The zeroth
order comparison is obtained separately from the stationary point and
the value of the position on the flat slice. -/
theorem surface_bound (jets : Jet g f 12 B) (position : Jet g p 12 C)
    (eq : ∀ i y, ∀ t ∈ Icc g.b (g.H i y), ∀ x ∈ Ioo (-g.R) g.R,
      p i (t,y,x) = g.P i 0 t y x)
    (he : 0 ≤ ε) (small : ε ≤ 1) (hr : 0 ≤ R)
    (angular : ∀ y, ∀ α : List Letter, α.length ≤ 9 → (∃ j : Fin 2, some j.succ ∈ α) →
      |tr v f α y| ≤ R*ε ∧ |tr v p α y| ≤ R*ε)
    (β : List (Fin 2)) (hne : β ≠ []) (hw : β.length ≤ 8) (y : Angles) :
    |mixed basis β (T v) y| + |mixed basis β (chart v).center y| +
      |mixed basis β (chart v).location y| ≤ surfaceCost (min G.a G.k) (B+C+R) * ε := by
  have live := cap_mem g (pick v 0) 0
  have mem : (chart v).center 0 ∈ Ioo (-g.R) g.R := (chart v).inside 0
  have hb : 0 ≤ B := (abs_nonneg _).trans
    ((jets _ _ _ live _ mem).2 [] (by decide))
  have hc : 0 ≤ C := (abs_nonneg _).trans
    ((position _ _ _ live _ mem).2 [] (by decide))
  have cost : R*ε ≤ (B+C+R)*ε := mul_le_mul_of_nonneg_right (by linarith) he
  exact d.positive_order (R := B+C+R) (n := 7) v clock jets position eq he small
    (by positivity)
    (trace_start v jets (by linarith) (fun y α h ang => (angular y α h ang).1.trans cost))
    (trace_start v position (by linarith) (fun y α h ang => (angular y α h ang).2.trans cost))
    (by decide) β hne hw y

end Tests

#print axioms Tests.surface_bound

end
end Cusp.FullSine
