import MHDFourCusp.TiltedMovingGradient

/-!
# Measured terminal derivatives of one tilted physical chart

Retain the actual limits of the normal words, including the first three
derivatives of the spacing. The physical column is the scaled eigenvector
plus spacing times a residual whose size is proportional to ε.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart db D dy Args)
open MaterialShrink (normalUnits normalUnits_upper samples)
open scoped ContDiff

variable {a b : Strip.Point 2} {P : Problem 2 State} {u : Development P}
  {q q₀ : Chart} {t₀ ε T B k r c C : ℝ} {i : Family} {g : Icc a b → ℝ} {w : Budget}
  {F : Point → Point} {G X A : Icc a b → ℝ} {R : Icc a b → State} {Z v : Icc a b → Q}

def pressureArgs (z : Q) : Args := (z.1,z.2.1.2)

theorem pressureArgs_dist (z w : Q) :
    dist (pressureArgs z) (pressureArgs w) ≤ dist z w := by
  simp only [pressureArgs,Prod.dist_eq]
  exact max_le_max le_rfl ((le_max_right _ _).trans (le_max_left _ _))

/-- At the common entry the physical state and both lateral slopes agree. -/
theorem Trial.source_args (d : Trial u q₀ t₀ i ε g w) (y : Icc a b)
    (smooth : Smooth q₀ (atLabel t₀ y))
    (field : q₀.u =ᶠ[𝓝 (q₀.graph (atLabel t₀ y))] u.sol) :
    d.q.args (d.F (atLabel 0 y)) = q₀.args (atLabel t₀ y) := by
  have hd := d.data 0 ⟨le_rfl,d.pos⟩ y
  simp only [d.clock,zero_mul,add_zero] at hd ⊢
  have meet : d.q.graph (atLabel t₀ y) = q₀.graph (atLabel t₀ y) := by
    simp only [Chart.graph,d.initial y]
  have agree : d.q.u =ᶠ[𝓝 (d.q.graph (atLabel t₀ y))] q₀.u :=
    hd.2.2.2.2.2.trans (by rw [meet]; exact field.symm)
  have germ := chart_germ_at_meeting (by rw [d.row]) hd.1 smooth (d.initial y) agree
  apply Prod.ext
  · change d.q.u (d.q.graph _) = q₀.u (q₀.graph _)
    rw [agree.self_of_nhds,meet]
  · exact funext fun j => DFunLike.congr_fun (germ.fderiv_eq (𝕜 := ℝ)) (dy j)

private theorem Trial.end_residual (d : Trial u q₀ t₀ i ε g w)
    (he : 0 < ε) (small : ε ≤ 1) (y : Icc a b) {z : Q}
    (close : ‖z - state d.q (d.F (atLabel 0 y))‖ ≤ ε^5) :
    ‖z.2.2.1‖ ≤ (w.B₀+1)*ε ∧ (symbols d.q.e).RegularAt z := by
  let f := state d.q (d.F (atLabel 0 y))
  have drift : dist (normalUnits ε z) (normalUnits ε f) ≤ ε^4 := by
    rw [dist_eq_norm,← map_sub]
    apply le_of_mul_le_mul_left _ he
    exact (normalUnits_upper he small _).trans (close.trans_eq (by ring))
  obtain ⟨_,_,spec,mem⟩ := physical_range he.ne' d.reg
  rw [← d.scaled] at spec
  refine ⟨?_,spec _ (mem _ (d.balls y (Metric.mem_closedBall.mpr drift)))⟩
  have bound : ‖normalUnits ε z‖ ≤ w.B₀+1 := by
    have init : ‖normalUnits ε f‖ ≤ w.B₀ := d.jets y [] (by simp)
    rw [dist_eq_norm] at drift
    linarith only [(norm_sub_norm_le _ _).trans drift,init,pow_le_one₀ he.le small (n := 4)]
  let s := normalUnits ε z
  have smallV : ‖ε⁻¹ • z.2.2.1‖ ≤ w.B₀+1 :=
    (norm_fst_le s.2.2).trans ((norm_snd_le s.2).trans ((norm_snd_le s).trans bound))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_eq_div] at smallV
  exact (div_le_iff₀ he).mp smallV

private theorem Trial.end_column (d : Trial u q₀ t₀ i ε g w)
    {y : Icc a b} {z z₁ : Q} (reg : (symbols d.q.e).RegularAt z)
    (end₀ : Tendsto (fun s => state d.q (d.F (atLabel s y))) (𝓝[<] d.T) (𝓝 z))
    (end₁ : Tendsto (fun s => jet [some 0] (state d.q ∘ d.F) (atLabel s y)) (𝓝[<] d.T) (𝓝 z₁)) :
    z₁.1 = d.q.e.vector (pressureArgs z) + z.2.1.1 • z.2.2.1 := by
  have hr : Tendsto (fun s => d.q.e.vector (d.q.args (d.F (atLabel s y)))) (𝓝[<] d.T)
      (𝓝 (d.q.e.vector (pressureArgs z))) :=
    reg.R.continuousAt.tendsto.comp (end₀.fst_nhds.prodMk_nhds end₀.snd_nhds.fst_nhds.snd_nhds)
  have hv := end₀.snd_nhds.fst_nhds.fst_nhds.smul end₀.snd_nhds.snd_nhds.fst_nhds
  refine tendsto_nhds_unique_of_eventuallyEq end₁.fst_nhds (hr.add hv) ?_
  filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
  have h := d.data s hs y
  exact (state_deriv h.1 h.2.2.1 h.2.2.2.1.self_of_nhds).trans
    (Chart.F_eq h.1.valid.positive.ne').symm

/-- Bounds and differentiations on the actual last line. The output
does not evaluate the trial field at its stopping time. -/
theorem Budget.last_derivatives (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w)
      {c C : ℝ} {m : ℝ → ℝ} {G X A : Icc a b → ℝ} {R : Icc a b → State} {Z : Icc a b → Q},
      Source u q₀ t₀ ε c k C a b →
      LastSpacing i ε 0 d.T (fun s (y : Icc a b) => d.q.J (d.F (atLabel s y))) m G →
      DomainTrace u d.q d.F d.T G X Z R A →
      ∃ Z₁ Z₂ Z₃ : Icc a b → Q,
        (∀ y, ‖Z₁ y‖ ≤ w.B₀+2 ∧ ‖Z₂ y‖ ≤ w.B₀+2 ∧ ‖Z₃ y‖ ≤ w.B₀+2 ∧
          k ≤ (Z₂ y).2.1.1 ∧ ‖(Z y).2.2.1‖ ≤ (w.B₀+1)*ε ∧
          dist (pressureArgs (Z y)) (q₀.args (atLabel t₀ y)) ≤ ε^5 ∧
          (Z₁ y).1 = d.q.e.vector (pressureArgs (Z y)) + G y • (Z y).2.2.1) ∧
        ∀ y, ∀ x ∈ span y,
          HasDerivAt (X ∘ line y) (G (line y x)) x ∧
          HasDerivAt (Z ∘ line y) (Z₁ (line y x)) x ∧
          HasDerivAt (Z₁ ∘ line y) (Z₂ (line y x)) x ∧
          HasDerivAt (Z₂ ∘ line y) (Z₃ (line y x)) x := by
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, ε^5 < k :=
    (show ContinuousAt (fun x : ℝ => x^5) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using hk)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,fee.filter_mono nhdsWithin_le_nhds,w.packed_bound i,
    packed_last (X := State) w.A w.C (Cartesian.spatial 2) Cartesian.e none some
      (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j)
      w.E w.Δ w.area w.B₀ w.J₀ w.hΔ w.ha w.hB i] with ε he small bound pack
  intro P u q₀ t₀ a b g d c C m G X A R Z src last trace
  have width : w.Δ*ε^2 ≤ b 0-a 0 := by
    linarith only [d.left,d.right,mul_pos w.hΔ (pow_pos he.1 2)]
  obtain ⟨_,_,jets⟩ := pack a b d.sub d.sides width d.area 0 d.T d.N
    (state d.q ∘ d.F) (fun β => jet β (d.q.Φ ∘ d.F)) d.S d.pos d.order d.low
    (fun s hs y => ⟨(d.data s hs y).1.valid.positive,(d.data s hs y).2.2.2.1⟩)
    (fun y => ⟨d.cap y,d.rate y⟩) d.jets d.paid d.upper
    (fun short => d.restart (by simpa only [zero_add] using short))
  obtain ⟨Z₀,_,l₀,_,e₀⟩ := jets [] (by simp)
  obtain ⟨Z₁,_,l₁,_,_⟩ := jets [some 0] (by simp)
  obtain ⟨Z₂,_,l₂,_,e₂⟩ := jets [some 0,some 0] (by simp)
  obtain ⟨Z₃,_,l₃,_,_⟩ := jets [some 0,some 0,some 0] (by simp)
  have eq : Z₀ = Z := funext fun y =>
    tendsto_nhds_unique (l₀.tendsto_at y) (trace.packed.tendsto_at y)
  subst Z₀
  have near (s) (hs : s ∈ Ico 0 d.T) (y : Icc a b) := (d.data s hs y).2.2.2.1
  have norm (β : Word) (len : β.length ≤ 12) {v : Icc a b → Q}
      (lim : TendstoUniformly
        (fun s (z : Icc a b) => jet β (state d.q ∘ d.F) (atLabel s z)) v (𝓝[<] d.T)) (y) :
      ‖v y‖ ≤ w.B₀+2 := by
    apply le_of_tendsto (lim.tendsto_at y).norm
    filter_upwards [Ico_mem_nhdsLT d.pos] with s hs using bound d s hs y β len
  refine ⟨Z₁,Z₂,Z₃,?_,?_⟩
  · intro y
    obtain ⟨size,reg⟩ := d.end_residual he.1 he.2.le y (z := Z y) (e₀ y)
    refine ⟨norm [some 0] (by simp) l₁ y,norm [some 0,some 0] (by simp) l₂ y,
      norm [some 0,some 0,some 0] (by simp) l₃ y,?_,size,?_,?_⟩
    · let W := jet [some 0,some 0] (state d.q ∘ d.F) (atLabel 0 y)
      let j := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
      have curvature : 2*k ≤ W.2.1.1 := by
        refine (src.curve y).trans_eq ?_
        rw [← d.source_bend y (src.smooth y) (src.field y)]
        exact jet_linear (near 0 ⟨le_rfl,d.pos⟩ y).self_of_nhds j [some 0,some 0]
      let v := Z₂ y - W
      have dv : |(Z₂ y).2.1.1 - W.2.1.1| ≤ ε^5 := by
        rw [← Real.norm_eq_abs]
        exact (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans (e₂ y)))
      linarith only [curvature,(abs_le.mp dv).1,small]
    · rw [← d.source_args y (src.smooth y) (src.field y)]
      refine (pressureArgs_dist _ (state d.q (d.F (atLabel 0 y)))).trans ?_
      rw [dist_eq_norm]
      exact e₀ y
    · rw [← trace.spacing y]
      exact d.end_column (y := y) reg (trace.packed.tendsto_at y) (l₁.tendsto_at y)
  · intro y x hx
    have shift := Cartesian.spatial_single (n := 2) 0
    refine ⟨?_,along d.pos shift near l₀ l₁ hx,along d.pos shift near l₁ l₂ hx,
      along d.pos shift near l₂ l₃ hx⟩
    refine hasDerivAt_of_tendstoUniformlyOn (s := span y) (g' := G ∘ line y) isOpen_Ioo
      (last.limit.comp (line y)).tendstoUniformlyOn ?_
      (fun a _ => (trace.position.comp (line y)).tendsto_at a) hx
    filter_upwards [Ico_mem_nhdsLT d.pos] with s hs v hv
    exact graph_deriv hv (d.data s hs _).1 (d.data s hs _).2.2.1

#print axioms Trial.source_args
#print axioms Budget.last_derivatives
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
