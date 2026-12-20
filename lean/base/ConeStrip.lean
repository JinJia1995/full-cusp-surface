import ConeFlow
import BranchInverse
import BranchData
import BranchUniform

/-!
# Identification in an exterior region

A comparison of physical fields can use a forward or a reversed
time coordinate. This permits two domains with a common initial
slice to cover a neighborhood at the entrance. The physical data
are compared only on the base of each domain.
-/
namespace Cusp.Reg
open Entry FromGraph Frame StripNorm Strip Chain Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {u v : D → E}

/-- A symmetric physical equation on a closed region of dependence.
The speed is controlled at the comparison state, here v. -/
structure ConeDomain (κ : Type) (n : ℕ) (u v : D → E) where
  e : κ → D
  t : κ
  σ : Fin (n+1) → κ
  k : Fin (n+1)
  o : ℝ → D
  L : Point n →L[ℝ] D
  lo : Point n
  up : Point n
  a : ℝ
  b : ℝ
  time : a < b
  C : Fin (n+1) → E → E →L[ℝ] E
  B : E → LocalEnergy.Form E
  F : Fin (n+1) → E → LocalEnergy.Form E
  s : System e t σ C B F 0 0
  d : Cone lo up e t σ o L k a b
  span : ∀ j, j ≠ t → ∃ w, L w = e j
  sides : Cone.Transverse lo up o L k a b v u
  phys : ∀ τ ∈ Icc a b, ∀ z ∈ Icc (d.left τ) (d.right τ),
    let x := o τ + L z
    v x ∈ s.W ∧ u x ∈ s.W ∧ Solves e t σ C v x ∧ Solves e t σ C u x ∧
    ∀ p, |F k (v x) p p| ≤ d.ν * B (v x) p p

def ConeDomain.contains (p : ConeDomain κ n u v) (x : D) : Prop :=
  ∃ τ ∈ Icc p.a p.b, ∃ z ∈ Icc (p.d.left τ) (p.d.right τ), x = p.o τ + p.L z

structure Exterior (κ : Type) (n : ℕ) (u v : D → E) extends ConeDomain κ n u v where
  base : ∀ z ∈ Icc lo up, u (o a + L z) = v (o a + L z)

/-- A comparison may be local. This allows two smooth extensions of
the same physical solution to use different values outside the slab.
The second alternative constructs the germ by propagation. -/
def Related (κ : Type) (n : ℕ) (u v : D → E) (x : D) : Prop :=
  (u =ᶠ[𝓝 x] v) ∨ ∃ p q : Exterior κ n u v, ∀ᶠ y in 𝓝 x, p.contains y ∨ q.contains y

theorem Exterior.equal (p : Exterior κ n u v) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    {x : D} (hx : p.contains x) : u x = v x := by
  obtain ⟨τ,hτ,z,hz,rfl⟩ := hx
  exact (p.s.propagate p.d p.span hv hu p.sides (fun z h => (p.base z h).symm)
    p.phys τ hτ z hz).symm

/-- At a restart, the old and new fields agree on a physical slice.
It suffices to cover a neighborhood by domains whose bases are in
that slice up to common periods. No equality of derivatives is imposed. -/
theorem ConeDomain.on_slice {Z : Type*} {Y : Z → D} {x : D}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (trace : ∀ z, u (Y z) = v (Y z))
    (cover : ∀ᶠ y in 𝓝 x, ∃ p : ConeDomain κ n u v, p.contains y ∧
      ∀ z ∈ Icc p.lo p.up, ∃ r d, p.o p.a + p.L z = Y r + d ∧
        Function.Periodic u d ∧ Function.Periodic v d) :
    u =ᶠ[𝓝 x] v := by
  filter_upwards [cover] with y h
  obtain ⟨p,here,inside⟩ := h
  have base (z) (hz : z ∈ Icc p.lo p.up) :
      u (p.o p.a + p.L z) = v (p.o p.a + p.L z) := by
    obtain ⟨r,d,hr,hu',hv'⟩ := inside z hz
    rw [hr,hu' _,hv' _,trace]
  exact (Exterior.equal ⟨p,base⟩ hu hv here)

theorem Related.germ {x : D} (r : Related κ n u v x)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : u =ᶠ[𝓝 x] v := by
  rcases r with same | ⟨p,q,h⟩
  · exact same
  · exact h.mono fun _ e => e.elim (p.equal hu hv) (q.equal hu hv)

end
end Cusp.Reg

/-!
# From the first and second physical solutions to graph bounds
-/
namespace Cusp.Reg
open Entry FromGraph Frame StripNorm Strip Chain Set MeasureTheory Filter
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
  {k : Fin (n+1)} {M : ℝ} {χ : D → ℝ} {τ : ℝ}

/-- The final comparison cell must still be wide enough for
the graph images used at its last time. -/
structure MovingRegion (R : Region e t o L E K N M) (k : Fin (n+1)) where
  d : Cone R.lo R.up e t R.dir o L k R.start R.stop
  speed : R.sys.Speed k d.ν

structure Handoff (R S : Region e t o L E K N M) (P : MovingRegion R k)
    (τ : ℝ) (χ : D → ℝ) : Prop where
  start : R.start = 0
  stop : R.stop = τ
  restart : S.start = τ
  left : P.d.left τ ≤ S.lo
  right : S.up ≤ P.d.right τ
  span : ∀ j, j ≠ t → ∃ w, L w = e j
  smooth : ContDiff ℝ ∞ χ

structure Live (R : Region e t o L E K N M) (k : Fin (n+1)) (U V : D → E) : Prop where
  regular : R.sys.Free R.lo R.up o L R.start R.stop R.gap U V
  sides : Cone.Transverse R.lo R.up o L k R.start R.stop U V

structure Prepared (R S : Region e t o L E K N M) (k : Fin (n+1))
    (χ : D → ℝ) (p : E) (U V Y Z : D → E) : Prop where
  first : Live R k U V
  restart : S.Restart χ p U V Y Z
  sides : Cone.Transverse S.lo S.up o L k S.start S.stop Y Z

variable {R S : Region e t o L E K N M}
  {U V Y Z : D → E} {p : E}

omit [DecidableEq κ] [Fintype κ] in
theorem Prepared.second (sol : Prepared R S k χ p U V Y Z) : Live S k Y Z :=
  ⟨⟨sol.restart.left.smooth,sol.restart.right.smooth,sol.restart.left.solves,
    sol.restart.right.solves,sol.restart.ref.margin,sol.restart.ref.ref⟩,sol.sides⟩

omit [DecidableEq κ] [Fintype κ] in
theorem Prepared.trace (sol : Prepared R S k χ p U V Y Z) :
    ∀ z ∈ Icc S.lo S.up, (Y - Z) (o S.start + L z) =
      χ (o S.start + L z) • (U - V) (o S.start + L z) := by
  intro z hz
  rw [Pi.sub_apply,sol.restart.left.trace z hz,sol.restart.right.trace z hz]
  exact modify_sub χ p U V _

variable [CompleteSpace E]

set_option maxHeartbeats 1700000 in
theorem transfer_bounds {P : MovingRegion R k} (j : Handoff R S P τ χ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ∀ (U V Y Z : D → E), Live R k U V → ContDiff ℝ ∞ Y → ContDiff ℝ ∞ Z →
      (∀ z ∈ Icc S.lo S.up, (Y - Z) (o S.start + L z) =
        χ (o S.start + L z) • (U - V) (o S.start + L z)) →
      mass e t N R.lo R.up o L U V 0 ≤ (ξ*δ)^2 →
      mass e t N R.lo R.up o L U V R.start ≤ (ξ*η)^2 ∧
      mass e t N S.lo S.up o L Y Z S.start ≤ (ξ*η)^2 := by
  obtain ⟨G,ε,hG,he,bound⟩ := R.sys.cone_comparison P.d P.speed R.order R.pos
  obtain ⟨H,hH,cut⟩ := cutoff_mass (E := E) N o S.start S.chart.widths j.span j.smooth
  have h : 0 ≤ H*G := mul_nonneg hH hG.le
  obtain ⟨δ,hd,small⟩ := shrink_small (add_pos_of_pos_of_nonneg zero_lt_one h) he hη
  refine ⟨δ,hd,?_⟩
  intro ξ hξ hξ' U V Y Z sol hy hz eq init
  rw [← j.start] at init
  obtain ⟨tiny,final⟩ := small ξ δ hξ hξ' hd.le le_rfl
  have ht : S.start ∈ Icc R.start R.stop := by rw [j.restart,← j.stop]; exact ⟨R.times,le_rfl⟩
  have f := sol.regular
  have growth := (bound U V f sol.sides (init.trans tiny) S.start ht).1
  have transfer := cut U V Y Z f.hu f.hv hy hz eq
  have sub : mass e t N S.lo S.up o L U V S.start ≤ P.d.movingMass N U V S.start := by
    have hl : P.d.left S.start ≤ S.lo := by rw [j.restart]; exact j.left
    have hr : S.up ≤ P.d.right S.start := by rw [j.restart]; exact j.right
    let f₀ := fun z => spatialDensity e t N U V (o S.start + L z)
    have cont : Continuous f₀ := (spatial_cont e t N f.hu f.hv).comp
      (continuous_const.add L.continuous)
    have inside : Icc S.lo S.up ⊆ Icc (P.d.left S.start) (P.d.right S.start) :=
      fun _ hz => ⟨hl.trans hz.1,hz.2.trans hr⟩
    unfold Cone.movingMass mass Cell.cellVolume
    rw [integral_subtype_comap measurableSet_Icc f₀,integral_subtype_comap measurableSet_Icc f₀]
    exact setIntegral_mono_set cont.integrableOn_Icc
      (ae_of_all _ (fun z => spatialDensity_nonneg e t N U V (o S.start + L z))) inside.eventuallyLE
  constructor
  · exact init.trans ((le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right h)).trans final)
  · refine transfer.trans ((mul_le_mul_of_nonneg_left
      (sub.trans (growth.trans (mul_le_mul_of_nonneg_left init hG.le))) hH).trans ?_)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)).trans final

set_option maxHeartbeats 1700000 in
theorem handoff_bounds {P : MovingRegion R k} (j : Handoff R S P τ χ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ∀ (p : E) (U V Y Z : D → E), Prepared R S k χ p U V Y Z →
      mass e t N R.lo R.up o L U V 0 ≤ (ξ*δ)^2 →
      mass e t N R.lo R.up o L U V R.start ≤ (ξ*η)^2 ∧
      mass e t N S.lo S.up o L Y Z S.start ≤ (ξ*η)^2 := by
  obtain ⟨δ,hδ,step⟩ := transfer_bounds j hη
  refine ⟨δ,hδ,?_⟩
  intro ξ hξ hξ' p U V Y Z sol init
  exact step ξ hξ hξ' U V Y Z sol.first sol.restart.left.smooth
    sol.restart.right.smooth sol.trace init

variable (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
  {X : ℝ → Icc lo up → D}


/-- At a comparison point the two inverse positions lie on a
common monotone segment. The original and auxiliary physical
solutions come from the same Cauchy values in the required domains. -/
def Matched {R : Region e t o L E K N w.L} (P : MovingRegion R k) (U V : D → E) (X : ℝ → Icc lo up → D)
    (τ : ℝ) (T : Set (Icc lo up)) (G r₀ : D → Q ι E) (Φ Ψ : D → ℝ) (W : D → E) : Prop :=
  τ ∈ Icc R.start R.stop ∧
  ∃ (Φ₁ Ψ₁ : D → ℝ) (Q₁ Q₀ : D → Q ι E),
    (∀ z ∈ T, ∃ i, x i = X τ z ∧ u i = U ∧ v i = V ∧ φ i = Φ₁ ∧ ψ i = Ψ₁ ∧
      q i = Q₁ ∧ r i = Q₀) ∧
    sliceMap k (o τ) L l Φ₁ '' (Subtype.val '' T) ⊆ Icc (P.d.left τ) (P.d.right τ) ∧
    ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
    (∀ z ∈ T, let y₀ := X τ z
      ChartData e t a y b G r₀ Φ l W A U₀ y₀ ∧
      ∃ (W₀ : D → E) (m M m' M' : ℝ),
        ChartData e t a y b r₀ r₀ Ψ l W₀ A U₀ y₀ ∧ ContDiff ℝ ∞ W₀ ∧
        Related κ n W U (graphMap e a l Φ y₀) ∧ Related κ n W₀ V (graphMap e a l Ψ y₀) ∧
        Φ y₀ ∈ Icc m M ∧ Φ₁ y₀ ∈ Icc m M ∧
        (∀ z ∈ Icc m M, 0 < branchSlope e a l b U y₀ z) ∧
        Ψ y₀ ∈ Icc m' M' ∧ Ψ₁ y₀ ∈ Icc m' M' ∧
        (∀ z ∈ Icc m' M', 0 < branchSlope e a l b V y₀ z))

set_option maxHeartbeats 2700000 in
theorem matched_patch {R : Region e t o L E K N w.L} (P : MovingRegion R k)
    (hL : L (Pi.single k 1) = e a) (hx : ∀ τ z, X τ z = o τ + L z.val)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ d : ℝ, 0 ≤ ξ → ξ ≤ 1 → 0 ≤ d → d ≤ δ →
    ∀ (U V : D → E), Live R k U V → mass e t N R.lo R.up o L U V R.start ≤ (ξ*d)^2 →
    ∀ τ T G r₀ Φ Ψ W, Matched w P U V X τ T G r₀ Φ Ψ W →
      w.restrict.Patch X k o L τ T (G-r₀) (Φ-Ψ) (ξ*η) := by
  obtain ⟨H,ε,hH,hε,bound⟩ := R.sys.cone_comparison P.d P.speed R.order R.pos
  obtain ⟨δ,hδ,size⟩ := shrink_small hH hε hη
  refine ⟨δ,hδ,?_⟩
  rintro ξ d hξ hξ' hd hd' U V sol init τ T G r₀ Φ Ψ W
    ⟨hτ,Φ₁,Ψ₁,Q₁,Q₀,cover,inside,hW,hΦ,hΨ,align⟩
  obtain ⟨small,final⟩ := size ξ d hξ hξ' hd hd'
  obtain ⟨growth,good⟩ := bound U V sol.regular sol.sides (init.trans small) τ hτ
  refine ⟨U,V,Φ₁,Ψ₁,Q₁,Q₀,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,hu,hv,hφ,hψ,hq,hr⟩ := cover z hz
    let p := sliceMap k (o τ) L l Φ₁ z.val
    have inc : p ∈ Icc (P.d.left τ) (P.d.right τ) :=
      inside (mem_image_of_mem _ (mem_image_of_mem _ hz))
    have loc : o τ + L p = graphMap e a l (φ i) (x i) := by
      rw [hi,hφ,hx]
      exact slice_graph hL z.val
    have atp := good p inc
    have safe : w.Safe i := by
      constructor
      · intro α ha ht
        rw [← loc,hu]
        exact (atp.low α ha ht).trans R.size
      · intro α ha ht
        rw [← loc,hv]
        exact (atp.ref α (by omega) ht).trans R.size
    exact ⟨⟨i,safe⟩,hi,hu,hv,hφ,hψ,hq,hr⟩
  · intro z hz
    obtain ⟨i,hi,hu,hv,hφ,hψ,hq,hr⟩ := cover z hz
    obtain ⟨g,W₀,m,M,m',M',g₀,hW₀,live,ref,l₁,l₂,s₁,r₁,r₂,s₂⟩ := align z hz
    have a₁ := w.actual i
    have a₂ := w.reference i
    have c₁ := w.hφ i
    have c₂ := w.hψ i
    rw [hi,hu,hφ,hq,hr] at a₁
    rw [hi,hv,hψ,hr] at a₂
    rw [hφ] at c₁
    rw [hψ] at c₂
    have su := sol.regular.hu
    have sv := sol.regular.hv
    exact branch_agree g a₁ g₀ a₂ hΦ c₁ hΨ c₂ hW su hW₀ sv
      (live.germ hW su) (ref.germ hW₀ sv) l₁ l₂ s₁ r₁ r₂ s₂
  · exact (mass_subset sol.regular.hu sol.regular.hv inside).trans
      (growth.trans ((mul_le_mul_of_nonneg_left init hH.le).trans final))

variable [DecidableEq ι] [Nonempty (Icc lo up)]
  {D₀ : Q ι E → LocalEnergy.Form E} {period : ι → D} {t₀ T : ℝ}
  {left right : Set (Icc lo up)} {r₀ : D → Q ι E} {Ψ : D → ℝ}

set_option maxHeartbeats 2300000 in
theorem cone_inputs {R S : Region e t o L E K N w.L}
    (P : MovingRegion R k) (outPlan : MovingRegion S k) (j : Handoff R S P t₀ χ)
    (hL : L (Pi.single k 1) = e a) (hx : ∀ τ z, X τ z = o τ + L z.val)
    (hl : MeasurableSet left) (hr : MeasurableSet right)
    (hΨ : ContDiff ℝ ∞ Ψ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ∀ (p : E) (U V Y Z : D → E), Prepared R S k χ p U V Y Z →
    mass e t N R.lo R.up o L U V 0 ≤ (ξ*δ)^2 →
    ∀ (g : GraphInterval e t a y b D₀ X r₀ l A U₀ period t₀ T),
      Matched w P U V X t₀ univ g.q r₀ g.φ Ψ g.U →
      (∀ τ ∈ Icc t₀ g.stop, Matched w outPlan Y Z X τ left g.q r₀ g.φ Ψ g.U ∧
        Matched w outPlan Y Z X τ right g.q r₀ g.φ Ψ g.U) →
      ordinary (Cell.cellVolume lo up) N e X (g.q-r₀) (g.φ-Ψ) t₀ ≤ (ξ*η)^2 ∧
      ∀ τ ∈ Icc t₀ g.stop, g.side (Cell.cellVolume lo up) N Ψ left right τ ≤ (ξ*η)^2 := by
  obtain ⟨θ,hθ,est⟩ := w.restrict.physical_inputs (B := D₀) (period := period)
    (t₀ := t₀) (T := T) (R := r₀) (fun α ha ht i => i.property.1 α ha ht)
    (fun α ha ht i => i.property.2 α ha ht) X k o L hL hx hl hr hΨ hη
  obtain ⟨d₀,h₀,p₀⟩ := matched_patch w P hL hx hθ
  obtain ⟨d₁,h₁,p₁⟩ := matched_patch w outPlan hL hx hθ
  let D' := min d₀ d₁
  have pD : 0 < D' := lt_min h₀ h₁
  obtain ⟨δ,hδ,step⟩ := handoff_bounds j pD
  refine ⟨δ,hδ,?_⟩
  intro ξ hξ hξ' p U V Y Z sol init g entry sides
  obtain ⟨hU,hY⟩ := step ξ hξ hξ' p U V Y Z sol init
  have start := p₀ ξ D' hξ hξ' pD.le (min_le_left _ _) U V sol.first hU
  have side := p₁ ξ D' hξ hξ' pD.le (min_le_right _ _) Y Z sol.second hY
  refine est g ξ (start _ _ _ _ _ _ _ entry) ?_
  intro τ hτ
  obtain ⟨lft,rgt⟩ := sides τ hτ
  exact ⟨side _ _ _ _ _ _ _ lft,side _ _ _ _ _ _ _ rgt⟩

end
end Cusp.Reg

/-!
# Starting the actual auxiliary branch

The control of the modified data precedes the call to local existence.
The local theorem only has to give a single solution for bounded
Cauchy data. It does not compare two solutions or prolong a graph.
-/
namespace Cusp.Reg
open Entry Chain Set Strip MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {k : Fin (n+1)} {e : κ → D} {t : κ}
  {o : ℝ → D} {L : Point n →L[ℝ] D} {M : ℝ}
  {R S : Region e t o L E K N M}
  {U V Y Z : D → E} {p : E} {τ : ℝ} {χ : D → ℝ}

theorem mass_triangle (R : Region e t o L E K N M)
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) (hY : ContDiff ℝ ∞ Y) :
    mass e t N R.lo R.up o L U Y R.start ≤
      2 * mass e t N R.lo R.up o L U V R.start +
      2 * mass e t N R.lo R.up o L V Y R.start := by
  let m := Cell.cellVolume R.lo R.up
  let X := liftCell R.lo R.up o L R.start
  have hx : Continuous X := continuous_const.add (L.continuous.comp continuous_subtype_val)
  have h₁ := Spatial.integrable_slice m ((spatial_cont e t N hU hV).comp hx)
  have h₂ := Spatial.integrable_slice m ((spatial_cont e t N hV hY).comp hx)
  have h₃ := Spatial.integrable_slice m ((spatial_cont e t N hU hY).comp hx)
  unfold mass
  rw [← integral_const_mul,← integral_const_mul]
  refine le_trans ?_ (le_of_eq (integral_add (h₁.const_mul 2) (h₂.const_mul 2)))
  refine integral_mono h₃ ((h₁.const_mul 2).add (h₂.const_mul 2)) ?_
  intro z
  change spatialDensity e t N U Y (X z) ≤
    2*spatialDensity e t N U V (X z) + 2*spatialDensity e t N V Y (X z)
  unfold spatialDensity
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro α _
  have tri := dist_triangle (mixed e α U (X z)) (mixed e α V (X z)) (mixed e α Y (X z))
  simp only [dist_eq_norm] at tri
  have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
  nlinarith only [sq,sq_nonneg (‖mixed e α U (X z) - mixed e α V (X z)‖ -
    ‖mixed e α V (X z) - mixed e α Y (X z)‖)]

variable [CompleteSpace E]

/- The cap A is fixed independently of the time of entrance.
localSolve may be applied on a time interval of the length given
by the basic local theorem at the larger cap 2 + 2 A. -/
set_option maxHeartbeats 2400000 in
theorem prepare {P : MovingRegion R k} (j : Handoff R S P τ χ)
    (A : ℝ) (base : D → E) (hb : ContDiff ℝ ∞ base)
    (localSolve : ∀ f : D → E, ContDiff ℝ ∞ f →
      Cone.Transverse S.lo S.up o L k S.start S.stop f f →
      (∀ z ∈ Icc S.lo S.up, f (o S.start + L z) ∈ S.sys.W) →
      mass e t N S.lo S.up o L f base S.start ≤ 2 + 2*A →
      ∃ W : D → E, S.Cauchy f W ∧ Cone.Transverse S.lo S.up o L k S.start S.stop W W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : E) (U V Z : D → E),
      Live R k U V →
      S.Cauchy (modify χ p V) Z → S.Reference Z →
      Cone.Transverse S.lo S.up o L k S.start S.stop Z Z →
      Cone.Transverse S.lo S.up o L k S.start S.stop (modify χ p U) (modify χ p U) →
      mass e t N S.lo S.up o L (modify χ p V) base S.start ≤ A →
      mass e t N R.lo R.up o L U V 0 ≤ δ^2 →
      ∃ Y, Prepared R S k χ p U V Y Z := by
  obtain ⟨B,hB,embed⟩ := low_uniform (E := E) S.chart.widths L e t S.dir
    S.sys.spatial S.chart.normal S.order
  let η := min 1 (S.gap/(1+B))
  have hg := S.pos
  have hη : 0 < η := lt_min zero_lt_one (div_pos hg (by positivity))
  obtain ⟨δ,hδ,step⟩ := transfer_bounds j hη
  refine ⟨δ,hδ,?_⟩
  intro p U V Z live sol ref per hper bound init
  let f := modify χ p U
  let g := modify χ p V
  have hf : ContDiff ℝ ∞ f := modify_smooth p j.smooth live.regular.hu
  have hV : ContDiff ℝ ∞ g := modify_smooth p j.smooth live.regular.hv
  have small := (step 1 zero_le_one le_rfl U V f g live hf hV
    (fun z _ => modify_sub χ p U V _) (by rwa [one_mul])).2
  rw [one_mul] at small
  have ge : mass e t N S.lo S.up o L f base S.start ≤ 2 + 2*A := by
    have he : η^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hη.le (min_le_left (1:ℝ) (S.gap/(1+B))) 2
    apply (mass_triangle S hf hV hb).trans
    have hv : mass e t N S.lo S.up o L g base S.start ≤ A := bound
    have hfg := small.trans he
    linarith only [hfg,hv]
  have state (z) (hz : z ∈ Icc S.lo S.up) : f (o S.start + L z) ∈ S.sys.W := by
    have h := embed (o S.start) f g hf hV [] (by simp) (by simp) ⟨z,hz⟩
    apply ref.margin S.start ⟨le_rfl,S.times⟩ ⟨z,hz⟩
    rw [Metric.mem_closedBall,dist_eq_norm]
    change ‖f (o S.start + L z) - Z (o S.start + L z)‖ ≤ S.gap
    rw [sol.trace z hz]
    have sq := Real.sqrt_le_sqrt small
    rw [Real.sqrt_sq hη.le] at sq
    have last : B * η ≤ S.gap := by
      have h₁ := (le_div_iff₀ (by positivity : 0 < 1+B)).mp
        (show η ≤ S.gap/(1+B) from min_le_right _ _)
      nlinarith only [h₁,hη]
    exact h.trans ((mul_le_mul_of_nonneg_left sq hB).trans last)
  obtain ⟨Y,hy,py⟩ := localSolve f hf hper state ge
  refine ⟨Y,live,⟨hy,sol,ref⟩,?_⟩
  intro s hs i hi z w hw
  exact ⟨(py s hs i hi z w hw).1,(per s hs i hi z w hw).1⟩

end
end Cusp.Reg
