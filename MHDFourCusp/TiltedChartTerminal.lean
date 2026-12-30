import MHDFourCusp.TiltedChartDifferential

/-!
# Joint terminal data in a fixed development

One limiting packed field Z and one limiting time jet v control both
the signed trace and the full space-time differential. Only the compact
range at the entrance is required in the paid-slice version below.
-/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Topology Set
open FullBoundary (Development Problem)
open PressureRows (Chart Eigen HasD db)
open Divergence (dt)
open MaterialShrink (normalUnits normalUnits_upper)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P}
  {a b : Strip.Point 2} {F : Point → Point} {q : Chart} {i : Family} {T ε B : ℝ}
  {G : Icc a b → ℝ} {m : ℝ → ℝ} {K W : Set Q} {e : Eigen}

def Dynamics (u : Development P) (q : Chart) (F : Point → Point) (T : ℝ)
    (G : Icc a b → ℝ) (i : Family) (ε B : ℝ) : Prop :=
  ∃ X Z R A v, DomainTrace u q F T G X Z R A ∧ Continuous v ∧
    Differential u q F T G i ε B Z v ∧
    (∀ s ∈ Ico 0 T, ∀ y : Icc a b,
      ‖v y - jet [none] (state q ∘ F) (atLabel s y)‖ ≤ B*(T-s)) ∧
    ∀ s ∈ Ico 0 T, ∀ y : Icc a b, Smooth q (F (atLabel s y))

theorem Dynamics.cusp (h : Dynamics u q F T G i ε B) : CauchyCusp u q F T G := by
  obtain ⟨X,Z,R,A,_,h,_⟩ := h
  exact ⟨X,Z,R,A,h⟩

theorem CauchyCusp.enrich (h : CauchyCusp u q F T G)
    (hT : 0 < T) (he : 0 < ε) (hB : 0 ≤ B)
    (last : LastSpacing i ε 0 T (fun s (y : Icc a b) => q.J (F (atLabel s y))) m G)
    (reg : NormalRows.Region (symbols e) K W) (heq : q.e = e.scaled ε)
    (smooth : ∀ s ∈ Ico 0 T, ∀ y : Icc a b,
      Smooth q (F (atLabel s y)) ∧ normalUnits ε (state q (F (atLabel s y))) ∈ K)
    (near : ∀ s ∈ Ico 0 T, ∀ y : Icc a b, ContDiffAt ℝ ∞ (state q ∘ F) (atLabel s y))
    (trace : ∃ v : Icc a b → Q, Continuous v ∧ TendstoUniformly
      (fun s (y : Icc a b) => jet [none] (state q ∘ F) (atLabel s y)) v (𝓝[<] T) ∧
      ∀ s ∈ Ico 0 T, ∀ y : Icc a b,
        ‖v y - jet [none] (state q ∘ F) (atLabel s y)‖ ≤ B*(T-s)) :
    Dynamics u q F T G i ε B := by
  obtain ⟨X,Z,R,A,d⟩ := h
  obtain ⟨v,cv,hv,err⟩ := trace
  obtain ⟨C,compact,spec,mem⟩ := physical_range he.ne' reg
  rw [← heq] at spec
  exact ⟨X,Z,R,A,v,d,cv,d.differential hT he hB last compact spec
    (fun s hs y => ⟨(smooth s hs y).1,mem _ (smooth s hs y).2⟩) near hv err,
    err,fun s hs y => (smooth s hs y).1⟩

/-- From an entrance ball in normalized coordinates to the *entire*
state range. The terminal value is used only as the common left limit. -/
theorem range_from_trace {f : ℝ → Icc a b → Q} {Z : Icc a b → Q}
    (hT : 0 < T) (he : 0 < ε) (he₁ : ε ≤ 1) (hB : 0 ≤ B)
    (fee : 2*B*T ≤ ε^5)
    (err : ∀ s ∈ Ico 0 T, ∀ y, ‖Z y - f s y‖ ≤ B*(T-s))
    (initial : ∀ y, Metric.closedBall (normalUnits ε (f 0 y)) (ε^4) ⊆ K) :
    ∀ s ∈ Ico 0 T, ∀ y, normalUnits ε (f s y) ∈ K := by
  intro s hs y
  apply initial y
  rw [Metric.mem_closedBall,dist_eq_norm,← map_sub]
  apply le_of_mul_le_mul_left _ he
  refine (normalUnits_upper he he₁ _).trans ?_
  have hf := dist_triangle (f s y) (Z y) (f 0 y)
  rw [dist_comm (f s y) (Z y),dist_eq_norm,dist_eq_norm,dist_eq_norm] at hf
  have h₀ := err 0 ⟨le_rfl,hT⟩ y
  linarith only [hf,err s hs y,h₀,fee,mul_nonneg hB hs.1]

/-- The time and contact labels are not given by an endpoint extension.
Mass is charged only on trial prefixes with the improving clock. -/
theorem terminal_of_paid (A C : Strip.Point 2) (E Δ area B₀ J₀ d : ℝ)
    (hΔ : 0 < Δ) (ha : 0 < area) (hB : 0 ≤ B₀) (hd : 0 < d) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {P : Problem 2 State} (u : Development P) (q : Chart) (F : Point → Point)
      (g : Point → ℝ) (e : Eigen) (K W : Set Q) (a b : Strip.Point 2) (N : ℕ) (T : ℝ)
      (S : Set ℝ),
      let f := state q ∘ F
      let L := Cartesian.spatial 2
      let J := spacingJet a b L Cartesian.e none f []
      let V := spacingJet a b L Cartesian.e none f [none]
      let m := packedMin a b L Cartesian.e none f
      let pos := fun β => jet β (q.Φ ∘ F)
      0 < T → 16 ≤ N → Icc a b ⊆ Icc A C → (∀ j, a j < b j) →
      a 0 ≤ -(Δ*ε^2) → Δ*ε^2 ≤ b 0 → area ≤ (b 1-a 1)*(b 2-a 2) →
      NormalRows.Region (symbols e) K W → q.e = e.scaled ε → Continuous g →
      (∀ y : Icc a b, Continuous (fun s => F (atLabel s y))) →
      (∀ y : Icc a b, 0 < Cartesian.time 2 (F (atLabel T y))) →
      (∀ s ∈ Ico 0 T, ∀ y : Icc a b, let x := atLabel s y
        Smooth q (F x) ∧ HasD x dt F (g x • dt) ∧ HasD x db F db ∧
        (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z) ∧ q.graph (F x) ∈ u.dom ∧
        q.u =ᶠ[𝓝 (q.graph (F x))] u.sol) →
      m 0 ≤ (51/50)*i.k*ε^51 →
      (∀ y, J 0 y ≤ 1 ∧ |V 0 y + ε*i.k| ≤ J₀*ε^2) →
      (∀ y : Icc a b, d*(y.val 0)^2 ≤ J 0 y) →
      (∀ y : Icc a b, ε^5 < jet [some 0,some 0] (q.J ∘ F) (atLabel 0 y)) →
      (∀ y : Icc a b, Metric.closedBall (normalUnits ε (f (atLabel 0 y))) (ε^4) ⊆ K) →
      (∀ y : Icc a b, ∀ β : Word, β.length ≤ 13 → ‖jet β (normalUnits ε ∘ f) (atLabel 0 y)‖ ≤ B₀) →
      (∀ t ∈ Ico 0 T, Time.Clock m 0 t (clockFactor i*ε) →
        (∀ s ∈ Icc 0 t, ∀ y, J s y ≤ 1) →
        (∀ s ∈ Icc 0 t, ∀ y, |V s y - V 0 y| ≤ 2*ε^5) →
        ∀ s ∈ Icc 0 t, PaidSlice a b L Cartesian.e none f pos N ε E s) →
      T ∈ upperBounds S →
      (T ≤ (51/49)*ε^50 → ∀ j > (0:ℝ), (∀ s ∈ Ico 0 T, j ≤ m s) →
        (∀ s ∈ Ico 0 T, PaidSlice a b L Cartesian.e none f pos N ε E s) → ∃ t ∈ S, T < t) →
      ∃ G, LastSpacing i ε 0 T J m G ∧ Dynamics u q F T G i ε (B₀+1) := by
  have h₁ : ∀ᶠ x : ℝ in 𝓝 0, 2*(B₀+1)*(51/49)*x^45 < 1 :=
    (show ContinuousAt (fun x : ℝ => 2*(B₀+1)*(51/49)*x^45) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have h₂ : ∀ᶠ x : ℝ in 𝓝 0, fastFactor i*(51/49)*x^47 < d*Δ^2 :=
    (show ContinuousAt (fun x : ℝ => fastFactor i*(51/49)*x^47) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using mul_pos hd (pow_pos hΔ 2))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,(h₁.and h₂).filter_mono nhdsWithin_le_nhds,
    packed_last (X := State) A C (Cartesian.spatial 2) Cartesian.e none some
      (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j)
      E Δ area B₀ J₀ hΔ ha hB i] with ε he small pack
  intro P u q F g e K W a b N T S f L J V m pos hT hN sub sides left right ar reg heq hg
    path positive data cap init floor curve balls jets mass upper restart
  have width : Δ*ε^2 ≤ b 0 - a 0 := by linarith only [left,right,mul_pos hΔ (pow_pos he.1 2)]
  have near (s) (hs : s ∈ Ico 0 T) (y : Icc a b) := (data s hs y).2.2.2.1
  obtain ⟨_,⟨G,endpt⟩,trace⟩ := pack a b sub sides width ar 0 T N f pos S hT hN cap
    (fun s hs y => ⟨(data s hs y).1.valid.positive,near s hs y⟩)
    init jets mass upper (fun short => restart (by simpa only [zero_add] using short))
  obtain ⟨Z,_,_,err,_⟩ := trace [] (by simp)
  have fee : 2*(B₀+1)*T ≤ ε^5 := by
    have hdim := mul_le_mul_of_nonneg_left endpt.duration (show 0 ≤ 2*(B₀+1) by positivity)
    linarith only [hdim,mul_lt_mul_of_pos_right small.1 (pow_pos he.1 5)]
  have centers := range_from_trace (f := fun s (y : Icc a b) => f (atLabel s y))
    hT he.1 he.2.le (by positivity : 0 ≤ B₀+1) fee err balls
  obtain ⟨C₀,hC₀,spec,mem⟩ := physical_range he.1.ne' reg
  rw [← heq] at spec
  have field (s) (hs : s ∈ Ico 0 T) (y : Icc a b) := (data s hs y).1
  have cubic := physical_cusp (q := q) (F := F) (B₀ := B₀) endpt hT hg hC₀ spec
    (fun s hs y => ⟨field s hs y,(data s hs y).2.1,(data s hs y).2.2.1,mem _ (centers s hs y)⟩)
    near trace (fun _ hz => zero_inside endpt hT he.1 hd hΔ left right small.2 floor hz) curve
  have hc := cubic.on_domain (u := u) hT path positive (fun s hs y => (data s hs y).2.2.2.2)
  obtain ⟨v,cv,lv,dv,_⟩ := trace [none] (by simp)
  exact ⟨G,endpt,hc.enrich hT he.1 (by positivity) endpt reg heq
    (fun s hs y => ⟨field s hs y,centers s hs y⟩)
    (fun s hs y => (near s hs y).self_of_nhds) ⟨v,cv,lv,dv⟩⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
