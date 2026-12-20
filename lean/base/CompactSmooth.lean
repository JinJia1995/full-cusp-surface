import AbstractEstimates
import LocalExistence
import ClassicalLifespan

/-!
# Smooth solutions from local existence alone

Choose a compact subset of the physical domain whose interior contains
the plane segments. The smooth estimates on that interior keep the
solution in one compact set throughout its lifespan. On any closed
prefix we bound its spatial first derivatives on each finite box.
The comparison with classical solutions then takes place in the full
physical domain.
-/
namespace Cusp.Cartesian
open Set Filter
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {R : ℝ} {period : Fin n → ℝ}
  {s T ε m M H Lp : ℝ} {U : Space n → E}

omit [FiniteDimensional ℝ E] in
/-- Compactness of a finite box controls the spatial derivatives up to
the initial time for every smooth solution. -/
theorem ClassicalFlow.of_smooth {X : Set E} (compact : IsCompact X) (safe : X ⊆ Ω)
    (periodic : ∀ i, Function.Periodic U (period i • e (some i.succ)))
    (sol : ∀ x, time n x ∈ Ico 0 T → U x ∈ interior X ∧ ContDiffAt ℝ ∞ U x ∧ equation A D U x) :
    ClassicalFlow period A D Ω T U := by
  intro q hq
  have here (x : Space n) (hx : time n x ∈ Icc 0 q) :=
    sol x ⟨hx.1,hx.2.trans_lt hq.2⟩
  have smooth (x : Space n) (hx : time n x ∈ Icc 0 q) : ContDiffAt ℝ 1 U x :=
    (here x hx).2.1.of_le (by simp)
  refine ⟨X,compact,safe,periodic,fun x hx => interior_subset (here x hx).1,
    fun x hx => (smooth x hx).continuousAt.continuousWithinAt,
    fun x hx => ⟨smooth x ⟨hx.1.le,hx.2⟩,(here x ⟨hx.1.le,hx.2⟩).2.2⟩,?_⟩
  intro r _
  obtain ⟨L,hL',grad⟩ := slab_gradient_bound period r 0 q U smooth
  exact ⟨L,hL',fun t ht z hz j => grad t ⟨ht.1.le,ht.2⟩ z hz (some j)⟩

/-- A terminal cusp rules out any longer classical flow with the same
initial values almost everywhere. -/
theorem ClassicalFlow.of_terminal {hr : 0 < R} {hp : ∀ i, 0 < period i}
    (u : ClassicalFlow period A D Ω T U) (sys : Branch.Symmetric A D B Ω)
    (hs : 0 < s) (lt : s < T) (path : TerminalCusp hr period hp U s T ε m M H Lp) :
    ClassicalLifespan period A D Ω T U := by
  have pos := hs.trans lt
  refine ⟨pos,u,?_⟩
  intro S _ V v same
  have equal := u.agree hr hp sys v same
  have le : S ≤ T := by
    by_contra! h
    obtain ⟨_,_,_,slab⟩ := v T ⟨pos.le,h⟩
    obtain ⟨z,p,_,_,_,_,_,_,_,_,_,_,_,_,no⟩ := path
    have here : time n ((axes hr period hp).labelLine T z p) ∈ Ioc 0 T := by
      rw [((axes hr period hp).labelLine_coord T z p).1]
      exact ⟨pos,le_rfl⟩
    apply no V (slab.pde _ here).1
    exact Eventually.of_forall fun x hx =>
      (equal x ⟨(hs.trans hx.1).le,hx.2⟩ (hx.2.trans h)).symm
  exact ⟨le,fun x hx => equal x ⟨hx.1,hx.2.trans_le le⟩ hx.2⟩

end Cusp.Cartesian

namespace Cusp.Branch
open Set Filter Cartesian SimpleWave Strip StripNorm
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

/-- A single compact set suffices for all choices of transverse periods
and for all the perturbations considered below. -/
theorem Symmetric.compact_profile (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) :
    ∃ X : Set E, IsCompact X ∧ X ⊆ Ω ∧ Symmetric A D B (interior X) ∧
      Profile A f w x₀ (interior X) := by
  obtain ⟨X,compact,safe,_,segments⟩ := Reg.compact_states sys.domain isCompact_empty
    (empty_subset _) prof.smooth.continuous prof.stationary prof.inside
  have sub : interior X ⊆ Ω := interior_subset.trans safe
  have small : Symmetric A D B (interior X) :=
    ⟨isOpen_interior,fun u hu => sys.metric u (sub hu),fun u hu => sys.positive u (sub hu),
      fun u hu => sys.symmetry u (sub hu),fun u hu => sys.longitudinal u (sub hu),
      fun i u hu => sys.transverse i u (sub hu),fun u hu => sys.adjA u (sub hu),
      fun i u hu => sys.adjD i u (sub hu)⟩
  have wave : Profile A f w x₀ (interior X) := {prof with inside := segments}
  exact ⟨X,compact,safe,small,wave⟩

set_option maxHeartbeats 3600000 in
theorem Symmetric.compact_estimates (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) (hd : 2 ≤ n+1) :
    ∃ (b₀ : Normal.Symbols (Fin n) E) (K : Set (Frame.Q (Fin n) E))
      (ref : Reference b₀ f w x₀ K) (win : ShapeWindow ref), b₀.D = D ∧
    ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    let hr := ref.width
    localExistence hr period hp A D Ω f →
    ∃ σ : ℝ, 0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let T₀ := Plane.T w x₀
    let s := T₀-τ
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ a b : Point n, a 0 < P-D₀ ∧ P+D₀ < b 0 ∧
      (∀ i : Fin n, b i.succ-a i.succ = period i) ∧
    ∃ ρ η C ε m M H Lp : ℝ, 0 < ρ ∧ ρ ≤ ref.c/50 ∧
    0 < η ∧ 0 < C ∧ 0 < ε ∧ 0 < m ∧ 0 < M ∧ 0 < H ∧ 0 < Lp ∧
    ∀ h : Point n → E, ContDiff ℝ ∞ h →
    (∀ z, D₀ ≤ |z 0-P| → h z = 0) →
    (∀ i : Fin n, Function.Periodic h (period i • (Pi.single i.succ 1 : Point n))) →
    let size := Real.sqrt (initialMass N a b h)
    size ≤ η →
    ∃ (T : ℝ) (U : Space n → E),
      T ∈ Ico (s+τ/2) (T₀+τ) ∧ |T-T₀| ≤ C*size ∧
      (∀ z, U (spatial n z) = f (z 0) + h z) ∧
      (∀ i, Function.Periodic U (period i • e (some i.succ))) ∧
      (∀ x, time n x ∈ Ico 0 T → U x ∈ Ω ∧ ContDiffAt ℝ ∞ U x ∧ equation A D U x) ∧
      ClassicalLifespan period A D Ω T U ∧
      TerminalCusp hr period hp U s T ε m M H Lp ∧
      ∃ F : Space n → E, (∀ x, time n x ∈ Ioo 0 T → U =ᶠ[𝓝 x] F) ∧
        SmoothResult (axes hr period hp) win (fun z => B z.1) A N F τ T (100*(C*size)) ρ := by
  obtain ⟨X,compact,safe,small,wave⟩ := sys.compact_profile prof
  have sub : interior X ⊆ Ω := interior_subset.trans safe
  obtain ⟨b₀,K,ref,win,dir,run⟩ := small.estimates wave hd
  refine ⟨b₀,K,ref,win,dir,?_⟩
  intro period hp hr lc
  have theory : localTheory hr period hp A D (interior X) f :=
    localExistence.compact_theory (p := directions D) lc sys X compact safe
  obtain ⟨σ,hσ,hs,short⟩ := run period hp theory
  refine ⟨σ,hσ,hs,?_⟩
  intro τ hτ tiny T₀ s
  obtain ⟨N₀,choose⟩ := short τ hτ tiny
  refine ⟨N₀,?_⟩
  intro N hN P D₀
  obtain ⟨a,b,left,right,width,ρ,η,C,ε,m,M,H,Lp,hρ,hρc,hη,hC,hε,hm,hM,hH,hL,solve⟩ :=
    choose N hN P D₀
  refine ⟨a,b,left,right,width,ρ,η,C,ε,m,M,H,Lp,hρ,hρc,hη,hC,hε,hm,hM,hH,hL,?_⟩
  intro h reg tail per size bound
  obtain ⟨T,U,life,err,trace,periodic,sol,_,path,graph⟩ := solve h reg tail per bound
  have early : 0 < s := sub_pos.mpr (tiny.trans_lt hs)
  have late : s < T := (lt_add_of_pos_right s (half_pos hτ)).trans_le life.1
  have flow := ClassicalFlow.of_smooth compact safe periodic sol
  exact ⟨T,U,life,err,trace,periodic,fun x hx => ⟨sub (sol x hx).1,(sol x hx).2⟩,
    flow.of_terminal sys early late path,path,graph⟩

set_option maxHeartbeats 3600000 in
theorem Symmetric.compact_smooth (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) (hd : 2 ≤ n+1) :
    ∃ (R : ℝ) (hr : 0 < R), ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    localExistence hr period hp A D Ω f →
    ∃ σ : ℝ, 0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let T₀ := Plane.T w x₀
    let s := T₀-τ
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ a b : Point n, a 0 < P-D₀ ∧ P+D₀ < b 0 ∧
      (∀ i : Fin n, b i.succ-a i.succ = period i) ∧
    ∃ η C ε m M H Lp : ℝ,
    0 < η ∧ 0 < C ∧ 0 < ε ∧ 0 < m ∧ 0 < M ∧ 0 < H ∧ 0 < Lp ∧
    ∀ h : Point n → E, ContDiff ℝ ∞ h →
    (∀ z, D₀ ≤ |z 0-P| → h z = 0) →
    (∀ i : Fin n, Function.Periodic h (period i • (Pi.single i.succ 1 : Point n))) →
    let size := Real.sqrt (initialMass N a b h)
    size ≤ η →
    ∃ (T : ℝ) (U : Space n → E),
      T ∈ Ico (s+τ/2) (T₀+τ) ∧ |T-T₀| ≤ C*size ∧
      (∀ z, U (spatial n z) = f (z 0) + h z) ∧
      (∀ i, Function.Periodic U (period i • e (some i.succ))) ∧
      (∀ x, time n x ∈ Ico 0 T → U x ∈ Ω ∧ ContDiffAt ℝ ∞ U x ∧ equation A D U x) ∧
      ClassicalLifespan period A D Ω T U ∧
      TerminalCusp hr period hp U s T ε m M H Lp := by
  obtain ⟨_,_,ref,_,_,run⟩ := sys.compact_estimates prof hd
  refine ⟨ref.r,ref.width,?_⟩
  intro period hp lc
  obtain ⟨σ,hσ,hs,short⟩ := run period hp lc
  refine ⟨σ,hσ,hs,?_⟩
  intro τ hτ small T₀ s
  obtain ⟨N₀,choose⟩ := short τ hτ small
  refine ⟨N₀,?_⟩
  intro N hN P D₀
  obtain ⟨a,b,left,right,width,_,η,C,ε,m,M,H,Lp,_,_,hη,hC,hε,hm,hM,hH,hL,solve⟩ :=
    choose N hN P D₀
  refine ⟨a,b,left,right,width,η,C,ε,m,M,H,Lp,hη,hC,hε,hm,hM,hH,hL,?_⟩
  intro h reg tail per size bound
  obtain ⟨T,U,life,err,trace,periodic,sol,long,path,_⟩ := solve h reg tail per bound
  exact ⟨T,U,life,err,trace,periodic,sol,long,path⟩

set_option maxHeartbeats 2600000 in
theorem Symmetric.compact_response (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hd : 2 ≤ n+1) :
    ∃ (R : ℝ) (hr : 0 < R), ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    localExistence hr period hp A D Ω f →
    ∀ P D₀ : ℝ, ∀ F : ℝ → Point n → E, ContDiff ℝ ∞ (Function.uncurry F) →
    (∀ z, F 0 z = f (z 0)) →
    (∀ r z, D₀ ≤ |z 0-P| → F r z = f (z 0)) →
    (∀ r, ∀ i : Fin n, Function.Periodic (F r) (period i • (Pi.single i.succ 1 : Point n))) →
    ∃ t₀ r₀ C ε m M H Lp : ℝ,
    0 < t₀ ∧ t₀ < Plane.T w x₀ ∧ 0 < r₀ ∧ 0 < C ∧
    0 < ε ∧ 0 < m ∧ 0 < M ∧ 0 < H ∧ 0 < Lp ∧
    ∀ r : ℝ, |r| ≤ r₀ →
    ∃ (T : ℝ) (U : Space n → E),
      t₀ < T ∧ |T-Plane.T w x₀| ≤ C*|r| ∧
      (∀ z, U (spatial n z) = F r z) ∧
      (∀ i, Function.Periodic U (period i • e (some i.succ))) ∧
      (∀ x, time n x ∈ Ico 0 T → U x ∈ Ω ∧ ContDiffAt ℝ ∞ U x ∧ equation A D U x) ∧
      ClassicalLifespan period A D Ω T U ∧
      TerminalCusp hr period hp U t₀ T ε m M H Lp := by
  obtain ⟨X,compact,safe,small,wave⟩ := sys.compact_profile prof
  have sub : interior X ⊆ Ω := interior_subset.trans safe
  obtain ⟨R,hr,run⟩ := small.response wave hd
  refine ⟨R,hr,?_⟩
  intro period hp lc P D₀ F smooth zero tail per
  have theory : localTheory hr period hp A D (interior X) f :=
    localExistence.compact_theory (p := directions D) lc sys X compact safe
  obtain ⟨t₀,r₀,C,ε,m,M,H,Lp,ht,lt,hr₀,hC,hε,hm,hM,hH,hL,solve⟩ :=
    run period hp theory P D₀ F smooth zero tail per
  refine ⟨t₀,r₀,C,ε,m,M,H,Lp,ht,lt,hr₀,hC,hε,hm,hM,hH,hL,?_⟩
  intro r hr'
  obtain ⟨T,U,late,err,trace,periodic,sol,_,path⟩ := solve r hr'
  have flow := ClassicalFlow.of_smooth compact safe periodic sol
  exact ⟨T,U,late,err,trace,periodic,fun x hx => ⟨sub (sol x hx).1,(sol x hx).2⟩,
    flow.of_terminal sys ht late path,path⟩

end
end Cusp.Branch
