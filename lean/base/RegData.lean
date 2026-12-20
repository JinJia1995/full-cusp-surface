import RegInitial

/-!
# Spatial derivatives of a single time trace

An affine spatial chart supplies a preimage for each spatial direction.
We differentiate only the restrictions to that chart. On a closed cell
of positive widths, uniqueness of the derivative within the cell also
gives the identities on its faces and at its corners.
-/
namespace Cusp.Reg
open Set Chain Strip
open scoped ContDiff
noncomputable section

variable {D : Type*} {κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {e : κ → D} {t : κ}
  {o : D} {L : Point n →L[ℝ] D} {f g : D → E}

theorem slice_words_on (hL : ∀ j, j ≠ t → ∃ w, L w = e j)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {S : Set (Point n)} (hs : UniqueDiffOn ℝ S)
    (h : ∀ z ∈ S, f (o + L z) = g (o + L z))
    (α : List κ) (ht : t ∉ α) (z : Point n) (hz : z ∈ S) :
    mixed e α f (o + L z) = mixed e α g (o + L z) := by
  induction α generalizing f g with
  | nil => exact h z hz
  | cons j α ih =>
    have hj : j ≠ t := fun he => ht (List.mem_cons.mpr (Or.inl he.symm))
    have ht' : t ∉ α := fun hm => ht (List.mem_cons.mpr (Or.inr hm))
    obtain ⟨w,hw⟩ := hL j hj
    rw [mixed_cons,mixed_cons]
    refine ih (Composition.smooth e [j] hf) (Composition.smooth e [j] hg) ?_ ht'
    intro v hv
    let X := fun a => o + L a
    have hx : HasFDerivAt X L v := L.hasFDerivAt.const_add _
    have h₁ := ((contDiff_infty_iff_fderiv.mp hf).1 (X v)).hasFDerivAt.comp v hx
    have h₂ := ((contDiff_infty_iff_fderiv.mp hg).1 (X v)).hasFDerivAt.comp v hx
    have he : EqOn (f ∘ X) (g ∘ X) S := fun a ha => h a ha
    have hd := hs.eq hv h₁.hasFDerivWithinAt (h₂.hasFDerivWithinAt.congr' he hv)
    unfold directional
    rw [← hw]
    exact DFunLike.congr_fun hd w

theorem slice_words (hL : ∀ j, j ≠ t → ∃ w, L w = e j)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ z, f (o + L z) = g (o + L z))
    (α : List κ) (ht : t ∉ α) (z : Point n) :
    mixed e α f (o + L z) = mixed e α g (o + L z) :=
  slice_words_on hL hf hg uniqueDiffOn_univ (fun a _ => h a) α ht z (mem_univ z)

theorem slice_words_Icc (hL : ∀ j, j ≠ t → ∃ w, L w = e j)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {lo up : Point n} (hw : ∀ i, lo i < up i)
    (h : ∀ z ∈ Icc lo up, f (o + L z) = g (o + L z))
    (α : List κ) (ht : t ∉ α) (z : Point n) (hz : z ∈ Icc lo up) :
    mixed e α f (o + L z) = mixed e α g (o + L z) := by
  have hi : (interior (Icc lo up)).Nonempty := by
    refine ⟨fun i => (lo i + up i)/2, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact pi_Icc_mem_nhds' (fun i => by linarith only [hw i])
      (fun i => by linarith only [hw i])
  exact slice_words_on hL hf hg (uniqueDiffOn_convex (convex_Icc lo up) hi) h α ht z hz

end
end Cusp.Reg

/-!
# A cutoff on the physical slice

The difference is compared with the zero field. Charging order N+2
to the difference keeps it above the range where the product estimate
would require a uniform pointwise bound. Every derivative on the cutoff
is bounded by compactness.
-/
namespace Cusp.Reg
open Entry Chain Set
open scoped ContDiff
noncomputable section

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutoff_bound (e : κ → D) (t : κ) (N : ℕ) (χ : D → ℝ)
    (hχ : ContDiff ℝ ∞ χ) {T : Set D} (hT : IsCompact T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : D → E), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      ∀ x ∈ T, ∀ α ∈ Cell.spatialWords t (N+1),
        ‖mixed e α (fun z => χ z • (u z-v z)) x‖ ≤
          C * Real.sqrt (spatialDensity e t N u v x) := by
  let I := {w : (D → E) × (D → E) × D //
    ContDiff ℝ ∞ w.1 ∧ ContDiff ℝ ∞ w.2.1 ∧ w.2.2 ∈ T}
  let x := fun i : I => i.val.2.2
  let u := fun i : I => i.val.1
  let v := fun i : I => i.val.2.1
  let δ := fun i : I => Real.sqrt (spatialDensity e t N (u i) (v i) (x i))
  have hc : Jet e t x x δ (N+1) 0 (N+1) 0 (fun _ => χ) (fun _ => χ) := by
    refine ⟨fun _ => hχ.contDiffAt,fun _ => hχ.contDiffAt,?_⟩
    intro α _ _
    obtain ⟨L,hL⟩ := hT.exists_bound_of_continuousOn
      (Composition.smooth e α hχ).continuous.continuousOn
    have h₀ := le_max_left (0 : ℝ) L
    refine ⟨_,h₀,fun i => ?_⟩
    have hb := (hL (x i) i.property.2.2).trans (le_max_right 0 L)
    exact ⟨hb,fun _ => hb,by rw [sub_self,norm_zero]; exact mul_nonneg h₀ (abs_nonneg _)⟩
  have hd : Jet e t x x δ (N+1) (N+2) (N+1) 0
      (fun i => u i - v i) (fun _ => (0 : D → E)) := by
    refine ⟨fun i => (i.property.1.sub i.property.2.1).contDiffAt,
      fun _ => contDiffAt_const,?_⟩
    intro α ha count
    have ht : t ∉ α := fun h => (not_le.mpr (List.count_pos_iff.mpr h)) count
    have hm := Cell.mem_spatialWords.mpr ⟨ha,ht⟩
    refine ⟨1,zero_le_one,fun i => ?_⟩
    rw [mixed_zero]
    change ‖(0 : E)‖ ≤ 1 ∧ (N+2+α.length ≤ N+1 →
      ‖mixed e α (u i - v i) (x i)‖ ≤ 1) ∧
        ‖mixed e α (u i - v i) (x i) - 0‖ ≤ 1 * |δ i|
    rw [norm_zero, sub_zero, one_mul, abs_of_nonneg (show 0 ≤ δ i from Real.sqrt_nonneg _)]
    refine ⟨zero_le_one,fun h => by omega,?_⟩
    have hu : ContDiff ℝ ∞ (u i) := i.property.1
    have hv : ContDiff ℝ ∞ (v i) := i.property.2.1
    rw [mixed_sub e α hu hv,Pi.sub_apply]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun β => ‖mixed e β (u i) (x i) - mixed e β (v i) (x i)‖ ^ 2)
      (fun _ _ => sq_nonneg _) hm)
  have hp := hc.smul hd (by omega)
  let S := Cell.spatialWords t (N+1)
  have word (α : S) := hp.bound α.val (Cell.mem_spatialWords.mp α.property).1
    (List.count_eq_zero_of_not_mem (Cell.mem_spatialWords.mp α.property).2).le
  unfold Control at word
  choose C hC using word
  have hn (α : S) : 0 ≤ C α := (hC α).1
  refine ⟨∑ α, C α,Finset.sum_nonneg (fun α _ => hn α),?_⟩
  intro f g hf hg z hz α hα
  let i : I := ⟨(f,g,z),hf,hg,hz⟩
  let a : S := ⟨α,hα⟩
  have h := ((hC a).2 i).2.2
  have zero : (fun w => χ w • (0 : D → E) w) = 0 := by funext w; simp
  rw [zero, mixed_zero] at h
  change ‖mixed e α (fun w => χ w • (f w - g w)) z - 0‖ ≤ C a * |δ i| at h
  rw [sub_zero, abs_of_nonneg (show 0 ≤ δ i from Real.sqrt_nonneg _)] at h
  have hle : C a ≤ ∑ β, C β := Finset.single_le_sum (fun β _ => hn β) (Finset.mem_univ a)
  exact h.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))

end
end Cusp.Reg

/-!
# A single initial norm for the entrance and both collars

A fixed first pair gives the entrance. A fixed second pair gives
both collars. Their differences are related only on the closed
spatial cell at the joining time. No time derivative is matched.
-/
namespace Cusp.Reg
open Entry FromGraph Frame StripNorm Strip Chain Set MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {e : κ → D} {t : κ}
  {o : ℝ → D} {L : Point n →L[ℝ] D} {M : ℝ}

set_option maxHeartbeats 1700000 in
theorem cutoff_mass (N : ℕ) (o : ℝ → D) (τ : ℝ)
    (wide : ∀ i, lo i < up i) (span : ∀ j, j ≠ t → ∃ w, L w = e j)
    {χ : D → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (u v U V : D → E),
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → ContDiff ℝ ∞ U → ContDiff ℝ ∞ V →
      (∀ z ∈ Icc lo up, (U - V) (o τ + L z) = χ (o τ + L z) • (u - v) (o τ + L z)) →
      mass e t N lo up o L U V τ ≤ H * mass e t N lo up o L u v τ := by
  let X := liftCell lo up o L τ
  have hX : Continuous X := continuous_const.add (L.continuous.comp continuous_subtype_val)
  obtain ⟨C,_,bound⟩ := cutoff_bound (E := E) e t N χ hχ (isCompact_range hX)
  let words := Cell.spatialWords t (N+1)
  let H := (words.card : ℝ) * C^2
  refine ⟨H,mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _),?_⟩
  intro u v U V hu hv hU hV matchAt
  have smooth : ContDiff ℝ ∞ (fun z => χ z • (u z - v z)) := hχ.smul (hu.sub hv)
  let m := Cell.cellVolume lo up
  have i₁ := Spatial.integrable_slice m ((spatial_cont e t N hU hV).comp hX)
  have i₀ := Spatial.integrable_slice m ((spatial_cont e t N hu hv).comp hX)
  unfold mass
  rw [← integral_const_mul]
  refine integral_mono i₁ (i₀.const_mul H) ?_
  intro z
  let P := spatialDensity e t N u v (X z)
  change spatialDensity e t N U V (X z) ≤ H * P
  calc
    _ ≤ ∑ _α ∈ words, C^2 * P := by
      refine Finset.sum_le_sum ?_
      intro α hα
      have tr := slice_words_Icc (o := o τ) (f := U - V) (g := fun y => χ y • (u y - v y))
        span (hU.sub hV) smooth wide matchAt
        α (Cell.mem_spatialWords.mp hα).2 z.val z.property
      rw [mixed_sub e α hU hV,Pi.sub_apply] at tr
      have eq : mixed e α U (X z) - mixed e α V (X z) =
          mixed e α (fun y => χ y • (u y - v y)) (X z) := tr
      rw [eq]
      have h := bound u v hu hv (X z) (mem_range_self z) α hα
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by
        simp only [P,mul_pow,Real.sq_sqrt (spatialDensity_nonneg e t N u v (X z))])
    _ = H * P := by simp only [H,Finset.sum_const,nsmul_eq_mul,mul_assoc]

/-- The two cells agree in space. The auxiliary slab starts at the
last time of the first slab, when the smooth multiplier is applied. -/
structure Join (pre aux : Region e t o L E K N M) (τ : ℝ) (χ : D → ℝ) : Prop where
  start : pre.start = 0
  stop : pre.stop = τ
  restart : aux.start = τ
  left : aux.lo = pre.lo
  right : aux.up = pre.up
  span : ∀ j, j ≠ t → ∃ w, L w = e j
  smooth : ContDiff ℝ ∞ χ

/-- This predicate contains no norm bound. -/
structure Branches (pre aux : Region e t o L E K N M) (τ : ℝ) (χ : D → ℝ)
    (u v U V : D → E) : Prop where
  first : pre.sys.Regular pre.lo pre.up o L pre.start pre.stop pre.gap u v
  second : aux.sys.Regular aux.lo aux.up o L aux.start aux.stop aux.gap U V
  cutoff : ∀ z ∈ Icc pre.lo pre.up,
    (U - V) (o τ + L z) = χ (o τ + L z) • (u - v) (o τ + L z)

variable [CompleteSpace E]

set_option maxHeartbeats 1600000 in
theorem initial_masses {pre aux : Region e t o L E K N M}
    {τ : ℝ} {χ : D → ℝ} (j : Join pre aux τ χ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ∀ (u v U V : D → E), Branches pre aux τ χ u v U V →
      mass e t N pre.lo pre.up o L u v 0 ≤ (ξ*δ)^2 →
      mass e t N pre.lo pre.up o L u v pre.start ≤ (ξ*η)^2 ∧
      mass e t N aux.lo aux.up o L U V aux.start ≤ (ξ*η)^2 := by
  obtain ⟨G,ε,hG,hε,first⟩ := pre.sys.comparison pre.chart pre.order pre.times pre.pos
  obtain ⟨H,hH,cut⟩ := cutoff_mass (E := E) N o τ pre.chart.widths j.span j.smooth
  have h : 0 ≤ H*G := mul_nonneg hH hG.le
  obtain ⟨δ,hd,small⟩ := shrink_small (add_pos_of_pos_of_nonneg zero_lt_one h) hε hη
  refine ⟨δ,hd,?_⟩
  intro ξ hξ hξ' u v U V sol init
  rw [← j.start] at init
  obtain ⟨tiny,final⟩ := small ξ δ hξ hξ' hd.le le_rfl
  have ht : τ ∈ Icc pre.start pre.stop := by rw [← j.stop]; exact ⟨pre.times,le_rfl⟩
  have growth := (first u v sol.first (init.trans tiny) τ ht).1
  have transfer := cut u v U V sol.first.hu sol.first.hv sol.second.hu sol.second.hv sol.cutoff
  constructor
  · exact init.trans ((le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right h)).trans final)
  · rw [j.left,j.right,j.restart]
    refine transfer.trans ((mul_le_mul_of_nonneg_left
      (growth.trans (mul_le_mul_of_nonneg_left init hG.le)) hH).trans ?_)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)).trans final

end
end Cusp.Reg

/-!
# The same physical fields on all time prefixes

The geometry may be verified separately for each graph. Its entrance
is covered by the first pair and its two sides by the second pair.
The two pairs and the multiplier are fixed across all prefixes.
-/
namespace Cusp.Reg
open Entry FromGraph Frame StripNorm Strip Chain Set MeasureTheory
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

variable (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
  {X : ℝ → Icc lo up → D} {k : Fin (n+1)}


/-- Identification of the comparison graphs with a fixed physical
pair in the prescribed region. -/
def Covers (R : Region e t o L E K N w.L)
    (U V : D → E)
    (X : ℝ → Icc lo up → D) (k : Fin (n+1)) (τ : ℝ) (S : Set (Icc lo up))
    (G : D → Q ι E) (g : D → ℝ) : Prop :=
  τ ∈ Icc R.start R.stop ∧
  ∃ (Φ Ψ : D → ℝ) (Q₁ Q₀ : D → Q ι E),
    (∀ z ∈ S, ∃ i, x i = X τ z ∧ u i = U ∧ v i = V ∧ φ i = Φ ∧ ψ i = Ψ ∧
      q i = Q₁ ∧ r i = Q₀) ∧
    (∀ z ∈ S, G =ᶠ[𝓝 (X τ z)] (Q₁-Q₀) ∧ g =ᶠ[𝓝 (X τ z)] (Φ-Ψ)) ∧
    sliceMap k (o τ) L l Φ '' (Subtype.val '' S) ⊆ Icc R.lo R.up

theorem Covers.patch {R : Region e t o L E K N w.L}
    {U V : D → E} {τ ε : ℝ} {S : Set (Icc lo up)} {G : D → Q ι E} {g : D → ℝ}
    (h : Covers w R U V X k τ S G g)
    (sol : R.sys.Regular R.lo R.up o L R.start R.stop R.gap U V)
    (init : mass e t N R.lo R.up o L U V R.start ≤ ε^2) :
    InitialPatch w R X k τ S G g ε := by
  obtain ⟨time,Φ,Ψ,Q₁,Q₀,cover,agree,inside⟩ := h
  exact ⟨time,U,V,Φ,Ψ,Q₁,Q₀,cover,agree,inside,sol,init⟩

variable [CompleteSpace E] [DecidableEq ι] [Nonempty (Icc lo up)]
  {D₀ : Q ι E → LocalEnergy.Form E} {period : ι → D} {t₀ T : ℝ}
  {left right : Set (Icc lo up)} {r₀ : D → Q ι E} {Ψ : D → ℝ}

/- The initial spatial mass at time zero controls both ordinary
bounds, uniformly over the amplitude and the graph. -/
set_option maxHeartbeats 2500000 in
theorem single_inputs {pre aux : Region e t o L E K N w.L}
    {χ : D → ℝ} (j : Join pre aux t₀ χ)
    (hL : L (Pi.single k 1) = e a) (hx : ∀ τ z, X τ z = o τ + L z.val)
    (hl : MeasurableSet left) (hr : MeasurableSet right)
    (hΨ : ContDiff ℝ ∞ Ψ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Branches pre aux t₀ χ u₁ v₁ u₂ v₂ →
    mass e t N pre.lo pre.up o L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    ∀ (g : GraphInterval e t a y b D₀ X r₀ l A U₀ period t₀ T),
      Covers w pre u₁ v₁ X k t₀ univ (g.q-r₀) (g.φ-Ψ) →
      (∀ τ ∈ Icc t₀ g.stop, Covers w aux u₂ v₂ X k τ left (g.q-r₀) (g.φ-Ψ) ∧
        Covers w aux u₂ v₂ X k τ right (g.q-r₀) (g.φ-Ψ)) →
      ordinary (Cell.cellVolume lo up) N e X (g.q-r₀) (g.φ-Ψ) t₀ ≤ (ξ*η)^2 ∧
      ∀ τ ∈ Icc t₀ g.stop, g.side (Cell.cellVolume lo up) N Ψ left right τ ≤ (ξ*η)^2 := by
  obtain ⟨θ,hθ,est⟩ := initial_inputs w (D₀ := D₀) (period := period) (t₀ := t₀)
    (T := T) (r₀ := r₀) pre aux aux hL hx hl hr hΨ hη
  obtain ⟨δ,hδ,step⟩ := initial_masses j hθ
  refine ⟨δ,hδ,?_⟩
  intro ξ hξ hξ' u₁ v₁ u₂ v₂ sol init g entry sides
  obtain ⟨p,q⟩ := step ξ hξ hξ' u₁ v₁ u₂ v₂ sol init
  refine est g ξ hξ hξ' (Covers.patch w entry sol.first p) ?_
  intro τ hτ
  obtain ⟨a,b⟩ := sides τ hτ
  exact ⟨Covers.patch w a sol.second q,Covers.patch w b sol.second q⟩

end
end Cusp.Reg
