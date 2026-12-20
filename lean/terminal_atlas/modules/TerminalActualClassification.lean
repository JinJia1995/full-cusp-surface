import TerminalFiniteClosedGraph
import TerminalChartCoverage
import TerminalPeriodicClassification
import TerminalUniformTrace

namespace Cusp.Cartesian
open Set Filter SimpleWave Strip Chain StripNorm Frame
open Cusp.TerminalUpgrade
open scoped Topology ContDiff

variable {n : ℕ} {R : ℝ} {period : Fin n → ℝ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s B T p d C : ℝ} {V : Space n → E}
  {b : Normal.Symbols (Fin n) E}

/-- Match a closed chart of the actual solution with its actual exterior
bound. The conclusion is the physical singular set, on the whole periodic
cover, not merely the set of characteristic labels. -/
theorem classify_actual_finite_graph (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (ht : s < T) (hb : T ≤ B) (hd : 0 < d) (hC : 0 < C)
    (per : ∀ i, Function.Periodic V ((axes hr period hp).period i))
    (G : Icc s B × Icc (lower R) (upper R period) → Fin 5 → Q (Fin n) E × ℝ)
    (hG : Continuous G)
    (hn : ∀ z, 0 ≤ (G (⟨T,ht.le,hb⟩,z) 0).1.2.1.1)
    (reg : ∀ (u : Icc s B), u.val ∈ Ioo s T → ∀ z,
      let J := (G (u,z) 0).1.2.1.1
      let X := (axes hr period hp).labelLine u z (G (u,z) 0).2
      0 < J ∧ J * b.ℓ (directional e (some 0) V X) = 1 ∧
      J * ‖directional e (some 0) V X‖ ≤ C ∧
      ∀ j : Fin n, J * ‖directional e (some j.succ) V X‖ ≤ C)
    (deviation : ∀ u : Icc s B, u.val ∈ Ioo s T →
      ∃ ref : ℝ → ℝ, ref (-R/4) ≤ p-3*d ∧ p+3*d ≤ ref (R/4) ∧
        ∀ z, |(G (u,z) 0).2 - ref (z.val (axes hr period hp).k)| ≤ d/2)
    (exterior : ∀ a > 0, ∃ M : ℝ, ∀ x, time n x ∈ Ioo s T →
      |longitudinal n x| ≤ a → 2*d < |longitudinal n x-p| → spatialGradSize V x ≤ M) :
    ∀ x, PhysicalGradientSingular (time n) (spatialGradSize V) T x ↔
      ∃ (z : Icc (lower R) (upper R period)) (m : Fin n → ℤ),
        let g := G (⟨T,ht.le,hb⟩,z) 0
        g.1.2.1.1 = 0 ∧ (axes hr period hp).labelLine T z g.2 + latticeShift period m = x := by
  classical
  let cell := Icc (lower R) (upper R period)
  letI : CompactSpace cell := isCompact_iff_compactSpace.mp isCompact_Icc
  let timeClip := fun u : ℝ => (⟨max s (min u B),le_max_left _ _,
    max_le (ht.le.trans hb) (min_le_right _ _)⟩ : Icc s B)
  have clip (u : Icc s B) : timeClip u = u := Subtype.ext
    (by simp only [timeClip,min_eq_left u.prop.2,max_eq_right u.prop.1])
  let X : Icc s B × cell → Space n := fun g =>
    (axes hr period hp).labelLine g.1 g.2 (G g 0).2
  let J : Icc s B × cell → ℝ := fun g => (G g 0).1.2.1.1
  have cX : Continuous X := by
    exact (axes hr period hp).cylinder_continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (((continuous_apply 0).comp hG).snd.prodMk continuous_snd))
  have cJ : Continuous J := ((continuous_apply 0).comp hG).fst.snd.fst.fst
  let TT : Icc s B := ⟨T,ht.le,hb⟩
  let P₀ := fun z : cell => X (TT,z)
  let J₀ := fun z : cell => J (TT,z)
  let P := fun t z => X (timeClip t,z)
  let Jt := fun t z => J (timeClip t,z)
  have LP : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T-δ) T, ∀ z,
        dist (P t z) (P₀ z) < ε := by
    intro ε hε
    obtain ⟨δ,hδ,small⟩ := uniform_left_trace_of_closed_chart ht hb X cX ε hε
    refine ⟨δ,hδ,?_⟩
    intro t hj z
    obtain ⟨hmem,point⟩ := small t hj
    simpa only [P,P₀,clip (⟨t,hmem⟩ : Icc s B)] using point z
  have LJ : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T-δ) T, ∀ z,
        |Jt t z - J₀ z| < ε := by
    intro ε hε
    obtain ⟨δ,hδ,small⟩ := uniform_left_trace_of_closed_chart ht hb J cJ ε hε
    refine ⟨δ,hδ,?_⟩
    intro t hj z
    obtain ⟨hmem,point⟩ := small t hj
    simpa only [Jt,J₀,Real.dist_eq,clip (⟨t,hmem⟩ : Icc s B)] using point z
  have htime (t : ℝ) (h : t ∈ Ioo s T) : t ∈ Icc s B := ⟨h.1.le,h.2.le.trans hb⟩
  have regular (t : ℝ) (hu : t ∈ Ioo s T) (z : cell) :
      0 < Jt t z ∧ Jt t z * b.ℓ (directional e (some 0) V (P t z)) = 1 ∧
      ∀ j : Fin (n+1), Jt t z * ‖directional e (some j) V (P t z)‖ ≤ C := by
    have fact := reg ⟨t,htime t hu⟩ hu z
    have sync := clip (⟨t,htime t hu⟩ : Icc s B)
    refine ⟨?_,?_,?_⟩
    · simpa only [Jt,J,sync] using fact.1
    · simpa only [Jt,J,P,X,sync] using fact.2.1
    · intro j
      cases j using Fin.cases with
      | zero => simpa only [Jt,J,P,X,sync] using fact.2.2.1
      | succ j => simpa only [Jt,J,P,X,sync] using fact.2.2.2 j
  have core (t : ℝ) (hu : t ∈ Ioo s T) (z : ℝ × cell) (hz : |z.1-p| ≤ 5*d/2) :
      (axes hr period hp).cylinder t z ∈ range (P t) := by
    let u : Icc s B := ⟨t,htime t hu⟩
    obtain ⟨ref,hl,hr',approx⟩ := deviation u hu
    have cφ : Continuous (fun z : cell => (G (u,z) 0).2) :=
      ((continuous_apply 0).comp (hG.comp (continuous_const.prodMk continuous_id))).snd
    have sync : timeClip t = u := clip u
    change _ ∈ range (fun q => (axes hr period hp).labelLine (timeClip t) q (G (timeClip t,q) 0).2)
    rw [sync]
    exact (axes hr period hp).central_coverage (s := t) hr cφ hl hr' approx z hz
  have fwd (z : cell) (hz : J₀ z = 0) :
      PhysicalGradientSingular (time n) (fun x => ‖directional e (some 0) V x‖) T (P₀ z) := by
    intro r hr' δ hδ M
    let L := max M 0 + 1
    let Eps := 1 / ((‖b.ℓ‖+1)*L)
    have he : 0 < Eps := by dsimp [Eps,L]; positivity
    obtain ⟨δP,hδP,hP⟩ := LP r hr'
    obtain ⟨δJ,hδJ,hJ⟩ := LJ Eps he
    let Δ := min (T-s) (min δ (min δP δJ))
    have hΔ : 0 < Δ := lt_min (sub_pos.mpr ht) (lt_min hδ (lt_min hδP hδJ))
    let v := T-Δ/2
    have middle (a : ℝ) (ha : Δ ≤ a) : v ∈ Ioo (T-a) T := ⟨by dsimp [v]; linarith,by dsimp [v]; linarith⟩
    have hv : v ∈ Ioo s T := by simpa only [sub_sub_cancel] using middle (T-s) (min_le_left _ _)
    have left := min_le_right (T-s) (min δ (min δP δJ))
    have hvd := middle δ (left.trans (min_le_left _ _))
    have hvp := middle δP (left.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hvj := middle δJ (left.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hreg := regular v hv z
    have nearJ : Jt v z < Eps := by simpa only [hz,sub_zero,abs_of_pos hreg.1] using hJ v hvj z
    refine ⟨P v z,hP v hvp z,?_,?_⟩
    · change time n ((axes hr period hp).labelLine (timeClip v) z (G (timeClip v,z) 0).2) ∈ _
      rw [((axes hr period hp).labelLine_coord (timeClip v) z _).1,
        clip (⟨v,htime v hv⟩ : Icc s B)]
      exact hvd
    · by_contra hh
      have notbig := le_of_not_gt hh
      let Y := directional e (some 0) V (P v z)
      have ny : ‖Y‖ ≤ L := notbig.trans (by dsimp [L]; linarith only [le_max_left M 0])
      have bb : b.ℓ Y ≤ (‖b.ℓ‖+1)*L := by
        calc
          _ ≤ ‖b.ℓ Y‖ := le_abs_self _
          _ ≤ ‖b.ℓ‖*‖Y‖ := b.ℓ.le_opNorm _
          _ ≤ (‖b.ℓ‖+1)*L := mul_le_mul (by linarith) ny (norm_nonneg _) (by positivity)
      have upper : (Jt v z)*((‖b.ℓ‖+1)*L) < 1 :=
        (lt_div_iff₀ (by dsimp [L]; positivity)).mp nearJ
      exact (not_lt_of_ge (le_of_eq hreg.2.1.symm))
        ((mul_le_mul_of_nonneg_left bb hreg.1.le).trans_lt upper)
  intro x
  exact spatialGradSize_singular_iff hr period hp ht hd hC.le per
    (cX.comp (continuous_const.prodMk continuous_id))
    (cJ.comp (continuous_const.prodMk continuous_id)) hn LP LJ (fun t ht z => ⟨(regular t ht z).1,(regular t ht z).2.2⟩) core exterior fwd x

end Cusp.Cartesian

#print axioms Cusp.Cartesian.classify_actual_finite_graph
