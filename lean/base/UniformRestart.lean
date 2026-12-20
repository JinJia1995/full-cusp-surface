import BranchRestart

/-!
# A common bound for physical derivatives on regular slices

We index the inverse derivative calculation by the solution, the time
and the label simultaneously. On the compact part of the coefficient
set where the spacing is at least j, the same inverse derivative bounds
apply to all these triples. The low norm is required only on the slice
under consideration.
-/
namespace Cusp.StripNorm
open Set Frame Weights Chain Entry FromGraph
open scoped ContDiff

variable {κ ι E : Type} {D Ω : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {l : D →L[ℝ] ℝ}
  {K : Set (Q ι E)} {t₀ Tmax ε j : ℝ} {r : D → Q ι E} {X : ℝ → Ω → D}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {A : E → E →L[ℝ] E} {U₀ : E} {period : ι → D} {ψ : D → ℝ} {d : ℕ}

set_option maxHeartbeats 5500000 in
theorem uniform_restart (ha : l (e a) = 1) (hy : ∀ i, l (e (y i)) = 0)
    (hX : Continuous (Function.uncurry X)) (hr : ContDiff ℝ ∞ r)
    (hψ : ContDiff ℝ ∞ ψ) (hk : IsCompact K)
    (hta : a ≠ t) (dirs : ∀ i, i ≠ t → i = a ∨ ∃ u, y u = i) (hj : 0 < j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (v : ℝ) (g : GraphInterval e t a y b S X r l A U₀ period t₀ Tmax),
      (∀ z, ContDiffAt ℝ ∞ g.U (graphMap e a l g.φ (X v z))) →
      v ∈ Icc t₀ g.stop → (∀ z, g.q (X v z) ∈ K) → g.low d ψ v ≤ ε →
      (∀ z, j ≤ graphJ g.q X v z) → ∀ z,
        g.U (graphMap e a l g.φ (X v z)) ∈ Prod.fst '' K ∧
        ∀ α ∈ Cell.spatialWords t (2*sob d+2),
          ‖mixed e α g.U (graphMap e a l g.φ (X v z))‖ ≤ M := by
  let m := 2*sob d+2
  have hm : m < 7*sob d := by unfold m sob; omega
  let B := K ∩ {u : Q ι E | j ≤ u.2.1.1}
  have hb : IsCompact B := hk.inter_right (isClosed_le continuous_const continuous_snd.fst.fst)
  let G := GraphInterval e t a y b S X r l A U₀ period t₀ Tmax
  let I := {p : ℝ × G × Ω //
    let v := p.1
    let g := p.2.1
    let z := p.2.2
    v ∈ Icc t₀ g.stop ∧ g.low d ψ v ≤ ε ∧ g.q (X v z) ∈ B ∧
      ContDiffAt ℝ ∞ g.U (graphMap e a l g.φ (X v z))}
  let v := fun i : I => i.val.1
  let g := fun i : I => i.val.2.1
  let z := fun i : I => i.val.2.2
  let x := fun i : I => X (v i) (z i)
  let q := fun i : I => (g i).q
  let φ := fun i : I => (g i).φ
  let U := fun i : I => (g i).U
  have time (i : I) : v i ∈ Icc t₀ Tmax :=
    ⟨i.property.1.1,i.property.1.2.trans (g i).time.2⟩
  have point (i : I) := (g i).eqn (v i) i.property.1 (z i)
  have here (i : I) : q i (x i) ∈ B := i.property.2.2.1
  obtain ⟨L,hL⟩ := compact_word_bound e m hX (t₀ := t₀) (t₁ := Tmax) (f := r)
    (fun _ _ _ => hr.contDiffAt)
  have jet : Jet e t x x (fun _ => 0) m 0 m 0 q q := by
    refine ⟨fun i => (point i).graph.contDiffAt,fun i => (point i).graph.contDiffAt,?_⟩
    intro α hα _
    refine ⟨max 0 (ε+L),le_max_left _ _,?_⟩
    intro i
    have h := point i
    have hf : ContDiff ℝ ∞ ((g i).q - r) := h.graph.sub h.ref
    have hg : ContDiff ℝ ∞ ((g i).φ - ψ) := h.position.sub hψ
    have hd := (envelope_le d e (join_smooth hf hg) hX).mp i.property.2.1
      α (hα.trans_lt hm) (z i)
    rw [join_mixed e α hf hg,mixed_sub e α h.graph h.ref,Pi.sub_apply] at hd
    have diff : ‖mixed e α (q i) (x i) - mixed e α r (x i)‖ ≤ ε := (norm_fst_le _).trans hd
    have bound : ‖mixed e α (q i) (x i)‖ ≤ max 0 (ε+L) :=
      (sub_le_iff_le_add.mp (norm_sub_norm_le (mixed e α (q i) (x i)) (mixed e α r (x i)))).trans
        ((add_le_add diff (hL α hα (v i) (time i) (z i))).trans (le_max_right _ _))
    exact ⟨bound,fun _ => bound,by simp⟩
  have base : Jet e t x x (fun _ => 0) m 0 m 0
      (fun i => U i ∘ graphMap e a l (φ i)) (fun i => U i ∘ graphMap e a l (φ i)) := by
    have fst : ∀ p ∈ B, ContDiffAt ℝ ∞ (@Prod.fst E (Normal.Geometry ι × Normal.State ι E)) p :=
      fun _ _ => contDiffAt_id.fst
    exact (jet.comp (by omega) hb here here fst).congr
      (fun i => (point i).chart.physical.pull) (fun i => (point i).chart.physical.pull)
  let W := Cell.spatialWords t m
  have word (α : W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : I,
      ‖mixed e α.val (U i) (graphMap e a l (φ i) (x i))‖ ≤ C := by
    obtain ⟨hlen,hsp⟩ := Cell.mem_spatialWords.mp α.property
    exact inverse_word (p := 0) (w := U) (φ := φ) hta ha hy dirs
      (fun i => (point i).position) (fun i => (point i).chart.phi_a)
      (fun i => (point i).chart.phi_y) hb here (fun _ hu => hj.trans_le hu.2) jet
      (fun i => i.property.2.2.2) α.val hsp (by omega) (base.weaken le_rfl hlen le_rfl)
  choose C hC using word
  have hn (α) := (hC α).1
  refine ⟨∑ α, C α,Finset.sum_nonneg (fun α _ => hn α),?_⟩
  intro τ run smooth hv inside low gap label
  let i : I := ⟨(τ,run,label),hv,low,⟨inside label,gap label⟩,smooth label⟩
  refine ⟨⟨_,inside label,(point i).chart.physical.pull.eq_of_nhds⟩,?_⟩
  intro α hα
  let w : W := ⟨α,hα⟩
  exact ((hC w).2 i).trans (Finset.single_le_sum (fun β _ => hn β) (Finset.mem_univ w))

end Cusp.StripNorm
