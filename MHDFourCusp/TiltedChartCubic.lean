import MHDFourCusp.TiltedChartResidue

/-!
# From the tilted packed trace to a singularity of the Cartesian field

The clock change may tilt the time slices, but fixes the normal direction.
We recover the longitudinal position from its evolution equation on the
regular slices. At every zero the residue is the actual right eigenvector,
and the fixed pressure row of the Cartesian gradient tends to +∞.
-/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open PressureRows (Chart HasD D db)
open Divergence (dt)
open scoped ContDiff

variable {a b : Strip.Point 2} {q : Chart} {F : Point → Point} {g : Point → ℝ}
  {s₀ T B₀ ε : ℝ} {i : Family} {G : Icc a b → ℝ} {m : ℝ → ℝ} {K : Set Q}

def atLabel (s : ℝ) (z : Strip.Point 2) : Point := s • dt + Cartesian.spatial 2 z

private theorem label_cont :
    Continuous (fun p : ℝ × Strip.Point 2 => atLabel p.1 p.2) :=
  (continuous_fst.smul continuous_const).add ((Cartesian.spatial 2).continuous.comp continuous_snd)

private theorem label_shift {x : ℝ} {z : Icc a b} (hx : x ∈ span z) (s : ℝ) :
    atLabel s (line z x) = atLabel s z + x • db := by
  rw [atLabel,line_eq hx,map_add,map_smul,Cartesian.spatial_single,← add_assoc]
  rfl

theorem graph_deriv {s x : ℝ} {z : Icc a b} (hx : x ∈ span z)
    (hs : Smooth q (F (atLabel s (line z x))))
    (hf : HasD (atLabel s (line z x)) db F db) :
    HasDerivAt (fun v => q.Φ (F (atLabel s (line z v))))
      (q.J (F (atLabel s (line z x)))) x := by
  have hd := (HasD.eval (hs.graph.differentiableAt (by simp)) db).comp hf
  have ht : HasDerivAt (fun v => atLabel s z + v • db) db x := by
    simpa only [one_smul] using ((hasDerivAt_id' x).smul_const db).const_add (atLabel s z)
  rw [label_shift hx] at hd ⊢
  rw [show q.J (F (atLabel s z + x • db)) = _ from hd.value.symm]
  refine (hd.diff.hasFDerivAt.comp_hasDerivAt x ht).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo _ _ from hx)] with v hv
  exact congrArg (q.Φ ∘ F) (label_shift hv s)

theorem state_deriv {x : Point} (hs : Smooth q (F x))
    (hf : HasD x db F db) (hp : ContDiffAt ℝ ∞ (state q ∘ F) x) :
    (jet [some 0] (state q ∘ F) x).1 = D db q.U (F x) := by
  have hd := (HasD.eval (hs.U.differentiableAt (by simp)) db).comp hf
  exact (jet_linear hp (ContinuousLinearMap.fst ℝ State _) [some 0]).symm.trans hd.value

theorem speed_bound (hg : Continuous g) (hk : IsCompact K)
    (reg : ∀ z ∈ K, (symbols q.e).RegularAt z)
    (fields : ∀ s ∈ Ico s₀ T, ∀ y : Icc a b, let x := atLabel s y
      Smooth q (F x) ∧ HasD x dt F (g x • dt) ∧ state q (F x) ∈ K) :
    ∃ C : ℝ, ∀ s ∈ Ico s₀ T, ∀ y : Icc a b, ∃ v,
      HasDerivAt (fun u => q.Φ (F (atLabel u y))) v s ∧ |v| ≤ C := by
  have hc : ContinuousOn (fun z => (ValueRate.rhs (symbols q.e) z).2) K :=
    fun z hz => (ValueRate.rhs_smooth (reg z hz)).continuousAt.snd.continuousWithinAt
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := s₀) (b := T) |>.prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
      (hg.comp label_cont).continuousOn
  refine ⟨A * B,?_⟩
  intro s hs y
  let x := atLabel s y
  obtain ⟨sm,hf,mem⟩ := fields s hs y
  have hd := (HasD.eval (sm.graph.differentiableAt (by simp)) (g x • dt)).comp hf
  have ht : HasDerivAt (fun u => atLabel u y) dt s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const dt).add_const (Cartesian.spatial 2 y)
  have ht' := hd.diff.hasFDerivAt.comp_hasDerivAt s ht
  refine ⟨D dt (q.Φ ∘ F) x,ht',?_⟩
  have eq : D dt (q.Φ ∘ F) x = g x * D dt q.Φ (F x) := by
    simpa only [D,map_smul,smul_eq_mul] using hd.value
  rw [eq,position_speed sm,abs_mul]
  have ha : |g x| ≤ A := hA (s,y.val) ⟨⟨hs.1,hs.2.le⟩,y.property⟩
  exact mul_le_mul ha (hB _ mem) (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Position, state, first state derivative and curvature are limits
on the same closed label cell. The blow-up assertion is in Cartesian
coordinates along the original graph, not in the pulled variables. -/
def PhysicalCusp (q : Chart) (F : Point → Point) (T : ℝ) (G : Icc a b → ℝ) : Prop :=
  ∃ (P : Icc a b → ℝ) (Z : Icc a b → Q) (R : Icc a b → State) (A : Icc a b → ℝ),
    Continuous P ∧ Continuous Z ∧ Continuous R ∧ Continuous A ∧
    TendstoUniformly (fun s (y : Icc a b) => q.Φ (F (atLabel s y))) P (𝓝[<] T) ∧
    TendstoUniformly (fun s (y : Icc a b) => state q (F (atLabel s y))) Z (𝓝[<] T) ∧
    TendstoUniformly (fun s (y : Icc a b) => D db q.U (F (atLabel s y))) R (𝓝[<] T) ∧
    TendstoUniformly (fun s (y : Icc a b) =>
      (jet [some 0,some 0] (state q ∘ F) (atLabel s y)).2.1.1) A (𝓝[<] T) ∧
    (∀ y, (Z y).2.1.1 = G y) ∧ (∃ y, G y = 0) ∧
    ∀ y, G y = 0 →
      CubicAt P (fun z => (Z z).1) R A q.e.ℓ y ∧
      R y = q.e.vector ((Z y).1,(Z y).2.1.2) ∧
      Tendsto (fun s => q.J (F (atLabel s y)) •
        D db q.u (q.graph (F (atLabel s y)))) (𝓝[<] T) (𝓝 (R y)) ∧
      Tendsto (fun s => q.e.ℓ (D db q.u (q.graph (F (atLabel s y))))) (𝓝[<] T) atTop

theorem physical_cusp
    (h : LastSpacing i ε s₀ T (fun s (y : Icc a b) => q.J (F (atLabel s y))) m G)
    (hT : s₀ < T) (hg : Continuous g) (hk : IsCompact K)
    (reg : ∀ z ∈ K, (symbols q.e).RegularAt z)
    (fields : ∀ s ∈ Ico s₀ T, ∀ y : Icc a b, let x := atLabel s y
      Smooth q (F x) ∧ HasD x dt F (g x • dt) ∧ HasD x db F db ∧ state q (F x) ∈ K)
    (near : ∀ s ∈ Ico s₀ T, ∀ y : Icc a b,
      ∀ᶠ x in 𝓝 (atLabel s y), ContDiffAt ℝ ∞ (state q ∘ F) x)
    (jets : ∀ β : Word, β.length ≤ 12 → ∃ v : Icc a b → Q, Continuous v ∧
      TendstoUniformly (fun s (y : Icc a b) => jet β (state q ∘ F) (atLabel s y)) v (𝓝[<] T) ∧
      (∀ s ∈ Ico s₀ T, ∀ y : Icc a b,
        ‖v y - jet β (state q ∘ F) (atLabel s y)‖ ≤ (B₀+1)*(T-s)) ∧
      ∀ y, ‖v y - jet β (state q ∘ F) (atLabel s₀ y)‖ ≤ ε^5)
    (inside : ∀ z, G z = 0 → (0:ℝ) ∈ span z)
    (curve : ∀ z : Icc a b, ε^5 < jet [some 0,some 0] (q.J ∘ F) (atLabel s₀ z)) :
    PhysicalCusp q F T G := by
  let φ := fun s (y : Icc a b) => q.Φ (F (atLabel s y))
  have hc (s) (hs : s ∈ Ico s₀ T) : Continuous (φ s) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    obtain ⟨sm,hf,_⟩ := fields s hs y
    exact (sm.graph.continuousAt.comp hf.diff.continuousAt).comp
      (f := fun y : Icc a b => atLabel s y)
      (label_cont.comp (continuous_const.prodMk continuous_subtype_val)).continuousAt
  obtain ⟨C,hC⟩ := speed_bound (a := a) (b := b) (s₀ := s₀) (T := T) (F := F) hg hk reg
    (fun s hs y => let p := fields s hs y; ⟨p.1,p.2.1,p.2.2.2⟩)
  have hd (s) (hs : s ∈ Ico s₀ T) (y : Icc a b) :=
    state_deriv (fields s hs y).1 (fields s hs y).2.2.1 (near s hs y).self_of_nhds
  have hcur (y : Icc a b) :
      ε^5 < (jet [some 0,some 0] (state q ∘ F) (atLabel s₀ y)).2.1.1 := by
    let j := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
    exact (curve y).trans_eq (jet_linear (near s₀ ⟨le_rfl,hT⟩ y).self_of_nhds j [some 0,some 0])
  obtain ⟨P,U,R,A,cP,_,cR,cA,lP,lU,lR,lA,ex,cubic⟩ :=
    cubic_of_traces (L := Cartesian.spatial 2) (e := Cartesian.e) (t := none)
      (n := some 0) (f := state q ∘ F) (φ := φ) (B₀ := B₀) h hT
      (Cartesian.spatial_single 0) near jets hc hC
      (fun s hs z x hx => graph_deriv hx (fields s hs _).1 (fields s hs _).2.2.1)
      q.e.ℓ (fun s hs y => (congrArg q.e.ℓ (hd s hs y)).trans
        (((fields s hs y).1.valid.gauge db).self_of_nhds.trans PressureRows.label_b))
      inside hcur
  obtain ⟨Z,cZ,lZ,_⟩ := jets [] (by simp)
  have hu : U = fun y => (Z y).1 := funext fun y =>
    tendsto_nhds_unique (lU.tendsto_at y) (lZ.tendsto_at y).fst_nhds
  have hj (y) : (Z y).2.1.1 = G y :=
    tendsto_nhds_unique (lZ.tendsto_at y).snd_nhds.fst_nhds.fst_nhds (h.limit.tendsto_at y)
  have ld : TendstoUniformly (fun s (y : Icc a b) => D db q.U (F (atLabel s y))) R (𝓝[<] T) := by
    intro V hV
    filter_upwards [Ico_mem_nhdsLT hT,lR V hV] with s hs hr y
    rw [← hd s hs y]
    exact hr y
  refine ⟨P,Z,R,A,cP,cZ,cR,cA,lP,lZ,ld,lA,hj,ex,?_⟩
  intro y hy
  have sm : ∀ᶠ s in 𝓝[<] T, Smooth q (F (atLabel s y)) := by
    filter_upwards [Ico_mem_nhdsLT hT] with s hs using (fields s hs y).1
  have mem : Z y ∈ K := by
    apply hk.isClosed.mem_of_tendsto (lZ.tendsto_at y)
    filter_upwards [Ico_mem_nhdsLT hT] with s hs using (fields s hs y).2.2.2
  obtain ⟨res,blow⟩ := residue (p := fun s => F (atLabel s y)) sm (lZ.tendsto_at y)
    (reg _ mem) ((hj y).trans hy)
  have eq := tendsto_nhds_unique (ld.tendsto_at y)
    (res.congr' (sm.mono fun _ h => (cartesian_gradient h).1))
  rw [hu] at cubic
  exact ⟨cubic y hy,eq,by rw [eq]; exact res,blow⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
