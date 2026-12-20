import LocalStability
import LocalCauchyLimit
import OpenSolution

/-!
# Local well-posedness for the physical system

The Cauchy problem is posed on the full periodic cylinder. Its time of
existence is uniform on compact state sets with bounded spatial norm.
The comparison cells and the number of derivatives in their energies
do not enter the statement. We use the continuous dependence clause
only when passing to limits of smooth solutions.
-/
namespace Cusp.Reg
open Set Filter Chain Frame Normal FromGraph SimpleWave Strip StripNorm Entry Weights MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {s r h v c ν : ℝ} {U V : D → E} {x : D}

variable [Fintype κ] [DecidableEq κ]
  {Ω : Set E} {m : Measure (ℝ × Icc lo up)}
  {base field : D → E} {T : ℝ}


def PhysicalEquation (e : κ → D) (t a : κ) (y : ι → κ) (b : Symbols ι E)
    (A : E → E →L[ℝ] E) (U : D → E) (x : D) : Prop :=
  directional e t U x + A (U x) (directional e a U x) +
    (∑ i, b.D i (U x) (directional e (y i) U x)) = 0

structure RegularStep (ax : Axes e t a y θ l lo up R) (b : Symbols ι E)
    (A : E → E →L[ℝ] E) (m : Measure (ℝ × Icc lo up)) (base : D → E)
    (J : Set E) (s r B : ℝ) (g U : D → E) : Prop where
  smooth : ContDiff ℝ ∞ U
  per : ∀ i, Function.Periodic U (ax.period i)
  trace : ∀ x, θ x = s → U x = g x
  equation : ∀ x, θ x ∈ Ioo (s-r) (s+r) → PhysicalEquation e t a y b A U x
  bounded : ∀ q ∈ Icc (s-r) (s+r), SliceBound ax m base J U q B
  energy : ContinuousOn (fun q => ∫ z, spatialDensity e t (2*sob (n+1)+1) U base
    (ax.cylinder q z) ∂m) (Icc (s-r) (s+r))

/-- Short-time Cauchy estimates for a uniformly bounded sequence of smooth
solutions. The step length depends on the initial slice bound C. A bound M
on the enlarged slab may depend on that slab. The condition mentions no
limiting functions. At time zero only the values from the right enter. -/
def ContinuousDependence (ax : Axes e t a y θ l lo up R)
    (b : Symbols ι E) (A : E → E →L[ℝ] E)
    (m : Measure (ℝ × Icc lo up)) (base : D → E) (Ω : Set E) : Prop :=
  ∀ H : Set E, IsCompact H → H ⊆ Ω → ∀ C : ℝ, 0 ≤ C →
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ u v : ℝ, 0 ≤ u → v ∈ Icc u (u+ρ) →
    ∀ W : ℕ → D → E, (∀ i j, Function.Periodic (W i) (ax.period j)) →
    (∃ h : ℝ, 0 < h ∧ ∃ M : ℝ, ∀ᶠ i in atTop, ∀ x, θ x ∈ Icc (max 0 (u-h)) (v+h) →
      ContDiffAt ℝ ∞ (W i) x ∧ PhysicalEquation e t a y b A (W i) x ∧
      SliceBound ax m base H (W i) (θ x) M) →
    (∀ᶠ i in atTop, SliceBound ax m base H (W i) u C) →
    SliceCauchy ax m W u →
    SliceCauchy ax m W v ∧
    (v = 0 → ∀ x, θ x = v → ∃ s ∈ 𝓝 x,
      UniformCauchySeqOn W atTop (s ∩ {y | 0 ≤ θ y})) ∧
    (0 < v → ∀ x, θ x = v → ∃ s ∈ 𝓝 x,
      UniformCauchySeqOn W atTop s ∧ UniformCauchySeqOn (fun i => fderiv ℝ (W i)) atTop s)

structure CauchyTheory (ax : Axes e t a y θ l lo up R) (b : Symbols ι E)
    (A : E → E →L[ℝ] E) (Ω : Set E) (m : Measure (ℝ × Icc lo up)) (base : D → E) : Prop where
  unique : ∀ s q r : ℝ, s ≤ q → s ≤ r → ∀ g : D → E, ∀ U V : D → E,
    CauchyStep e t a y b A ax.period Ω ax.cylinder s q (fun z => g (ax.cylinder s z)) U →
    CauchyStep e t a y b A ax.period Ω ax.cylinder s r (fun z => g (ax.cylinder s z)) V →
    ∀ x, θ x ∈ Icc s (min q r) → U x = V x
  solve : ∀ G H : Set E, IsOpen G → G ⊆ Ω → IsCompact H → H ⊆ G → ∀ C : ℝ, 0 ≤ C →
    ∃ r : ℝ, 0 < r ∧ ∃ J : Set E, IsCompact J ∧ J ⊆ G ∧ ∃ B : ℝ,
      ∀ s : ℝ, ∀ g : D → E, ContDiff ℝ ∞ g → (∀ i, Function.Periodic g (ax.period i)) →
      SliceBound ax m base H g s C → ∃ U, RegularStep ax b A m base J s r B g U

theorem CauchyTheory.restrict {G : Set E}
    (lc : CauchyTheory ax b A Ω m base) (sub : G ⊆ Ω) : CauchyTheory ax b A G m base := by
  constructor
  · intro u q w hq hw g U V first second
    apply lc.unique u q w hq hw g U V
    · exact ⟨first.1,first.2.1,fun v hv z =>
        ⟨sub (first.2.2 v hv z).1,(first.2.2 v hv z).2⟩⟩
    · exact ⟨second.1,second.2.1,fun v hv z =>
        ⟨sub (second.2.2 v hv z).1,(second.2.2 v hv z).2⟩⟩
  · exact fun O H ho inside => lc.solve O H ho (inside.trans sub)

theorem ContinuousDependence.restrict {G : Set E}
    (lc : ContinuousDependence ax b A m base Ω) (sub : G ⊆ Ω) :
    ContinuousDependence ax b A m base G := by
  intro H compact inside C hC
  exact lc H compact (inside.trans sub) C hC

theorem RegularStep.tube {J : Set E} {B : ℝ} {g : D → E}
    (step : RegularStep ax b A m base J s r B g U) (geo : Geometry ax aux b A ν)
    (states : J ⊆ aux.sys.W) (window : Icc h v ⊆ Ioo (s-r) (s+r)) :
    Tube ax aux h v U := by
  refine ⟨step.smooth,step.per,?_⟩
  intro x hx
  have time := window hx
  obtain ⟨z,Δ,eq,per,_⟩ := ax.cylinder_pair geo.span step.per step.per x
  have state := (step.bounded _ (Ioo_subset_Icc_self time)).1 z
  refine ⟨states ?_,?_⟩
  · exact (congrArg U eq |>.trans (per _)).symm ▸ state
  · filter_upwards [(θ.continuous.continuousAt (x := x)).eventually
      (isOpen_Ioo.mem_nhds time)] with p hp
    rw [geo.law (U p) (fun i => directional e i U p),← add_assoc]
    exact step.equation p hp

theorem CauchyTheory.local_theory (lc : CauchyTheory ax b A Ω m base)
    (ho : IsOpen Ω) (geo : Geometry ax aux b A ν) (sub : Ω ⊆ aux.sys.W) :
    LocalTheory ax aux b A Ω m base := by
  refine ⟨sub,lc.unique,?_⟩
  intro H compact inside M hM
  obtain ⟨ρ,hρ,J,_,hj,B,solve⟩ := lc.solve Ω H ho Subset.rfl compact inside M hM
  refine ⟨ρ/2,half_pos hρ,?_⟩
  intro u g sm per range finite bound
  obtain ⟨W,step⟩ := solve u g sm per ⟨range,finite,bound⟩
  have win : Icc u (u+ρ/2) ⊆ Ioo (u-ρ) (u+ρ) := by
    intro q hq
    exact ⟨(sub_lt_self _ hρ).trans_le hq.1,hq.2.trans_lt
      (add_lt_add_left (half_lt_self hρ) _)⟩
  exact ⟨W,step.tube geo (hj.trans sub) win,fun z => step.trace _ (ax.cylinder_coord u z).1,
    fun q hq z => hj ((step.bounded _ (Ioo_subset_Icc_self (win hq))).1 z)⟩

theorem ContinuousDependence.stability [CompleteSpace E] (lc : ContinuousDependence ax b A m base Ω)
    (geo : Geometry ax aux b A ν) : LocalStability ax aux m base Ω := by
  intro H compact inside C hC
  obtain ⟨ρ,hρ,step⟩ := lc H compact inside C hC
  refine ⟨ρ,hρ,?_⟩
  rintro u v hu hv W per ⟨δ,hδ,M,sol⟩ bound cau
  have physical := step u v hu hv W per ⟨δ,hδ,M,by
    filter_upwards [sol] with i hi
    intro x hx
    obtain ⟨sm,phys,norm⟩ := hi x hx
    exact ⟨sm,(geo.law.equation phys.2).self_of_nhds,norm⟩⟩ bound cau
  have jets (pos : 0 < v) (x) (hx : θ x = v) : LocalJets W x := by
    apply jets_from_cauchy _ (physical.2.2 pos x hx)
    have mem : θ x ∈ Ioo (max 0 (u-δ)) (v+δ) := by
      rw [hx]
      exact ⟨max_lt pos ((sub_lt_self u hδ).trans_le hv.1),lt_add_of_pos_right _ hδ⟩
    refine ⟨θ ⁻¹' Ioo (max 0 (u-δ)) (v+δ),θ.continuous.continuousAt
      (isOpen_Ioo.mem_nhds mem),?_⟩
    filter_upwards [sol] with i hi
    exact fun y hy => (hi y (Ioo_subset_Icc_self hy)).1
  refine ⟨physical.1,?_,jets⟩
  intro x hx
  rcases (hu.trans hv.1).eq_or_lt with zero | pos
  · exact values_from_cauchy (physical.2.1 zero.symm x hx)
  · exact (jets pos x hx).values θ

end
end Cusp.Reg
