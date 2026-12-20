import FullCuspPeriodic

/-!
# Fréchet differentiation of the mixed jets up to a terminal slice

The partial derivatives determine a continuous linear map on the four
coordinate directions. On an open time interval ending strictly before
the top, smooth approximants have no frozen time. Their linear maps
converge uniformly. Passing to the closure of the open strip gives the
one-sided derivative at the terminal slice.
-/
namespace Cusp.FullMixed
open Set Filter Cartesian SimpleWave Strip Chain StripNorm
open scoped Topology ContDiff
noncomputable section

section Assembly

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def assemble : (Cartesian.Index 2 → F) →L[ℝ] Coord →L[ℝ] F :=
  ∑ i : Cartesian.Index 2,
    ((ContinuousLinearMap.smulRightL ℝ Coord F)
      ((ContinuousLinearMap.proj i).comp pointL)).comp (ContinuousLinearMap.proj i)

theorem assemble_apply (v : Cartesian.Index 2 → F) (x : Coord) :
    assemble v x = ∑ i, pointL x i • v i := by
  unfold assemble
  rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  rfl

theorem assemble_dir (v : Cartesian.Index 2 → F) (i : Cartesian.Index 2) :
    assemble v (dir i) = v i := by
  simp [assemble_apply,point_dir,e,Pi.single_apply,ite_smul]

theorem pointL_inj : Function.Injective pointL := by
  intro x y h
  rw [pointL_eq,pointL_eq] at h
  exact Prod.ext (by simpa only [point_time] using congrFun h none)
    (Prod.ext (funext fun i => by simpa only [point_y] using congrFun h (some i.succ))
      (by simpa only [point_label] using congrFun h (some 0)))

theorem dir_ext {L M : Coord →L[ℝ] F} (h : ∀ i, L (dir i) = M (dir i)) : L = M := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : x = ∑ i, pointL x i • dir i := by
    apply pointL_inj
    ext j
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, point_dir, e, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
       mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hx,map_sum,map_sum]
  simp only [map_smul,h]

theorem assemble_uniform {U : Set Coord}
    {f : ℕ → Coord → Cartesian.Index 2 → F} {g : Coord → Cartesian.Index 2 → F}
    (h : ∀ i, TendstoUniformlyOn (fun n x => f n x i) (fun x => g x i) atTop U) :
    TendstoUniformlyOn (fun n x => assemble (f n x)) (fun x => assemble (g x)) atTop U := by
  apply assemble.uniformContinuous.comp_tendstoUniformlyOn
    (F := f) (f := g)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h' : ∀ᶠ n in atTop, ∀ i, ∀ x ∈ U, dist (g x i) (f n x i) < ε :=
    eventually_all.mpr fun i => Metric.tendstoUniformlyOn_iff.mp (h i) ε hε
  filter_upwards [h'] with n hn x hx
  exact (dist_pi_lt_iff hε).mpr fun i => hn i x hx

end Assembly


abbrev box (s T R : ℝ) : Set Coord :=
  Ioo s T ×ˢ (univ ×ˢ Ioo (-R) R)

theorem box_open (s T R : ℝ) : IsOpen (box s T R) :=
  isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo)

theorem box_convex (s T R : ℝ) : Convex ℝ (box s T R) :=
  (convex_Ioo s T).prod (convex_univ.prod (convex_Ioo _ _))

theorem box_closure {s T R : ℝ} (hs : s < T) (hR : 0 < R) :
    closure (box s T R) = Icc s T ×ˢ (univ ×ˢ Icc (-R) R) := by
  rw [box,closure_prod_eq,closure_prod_eq,closure_Ioo hs.ne,
    closure_Ioo (neg_lt_self hR).ne,closure_univ]

variable {period : Fin 2 → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {ℓ : E →L[ℝ] ℝ}
  {g : Branch.GraphSetup A D Ω f w x₀ ℓ} {hp : ∀ i, 0 < period i}
  {N : ℕ} {τ ξ ρ d Dext T : ℝ} {outer : Set E} {V : Space 2 → E}
  {G : Branch.GraphApproximation g hp N τ ξ ρ d Dext outer T V}


variable (J : G.Graph) {α : List (Cartesian.Index 2)} {t a : ℝ}

theorem interior_limit (hw : α.length ≤ 12) {u : ℝ} (hu : u < T) :
    TendstoUniformlyOn (fun i (x : Coord) => mixed e α (smoothLift J i) (point x))
      (liftJet J α) atTop (box (Plane.T w x₀-τ) u g.ref.r) := by
  have sub : box (Plane.T w x₀-τ) u g.ref.r ⊆ slab (Plane.T w x₀-τ) T :=
    fun _ h => ⟨h.1.1.le,(h.1.2.trans hu).le⟩
  apply ((frozen_uniform J hw).mono sub).congr
  filter_upwards [(J.family.finish.comp J.family.mono.tendsto_atTop).eventually
    (lt_mem_nhds hu)] with i hi x hx
  dsimp only [MixedGraph.stop]
  rw [min_eq_left (hx.1.2.trans (show u < J.p (J.family.sub i) from hi)).le,
    min_eq_left hx.2.2.2.le,max_eq_right hx.2.2.1.le]

theorem smoothLift_deriv (i : ℕ) (α : List (Cartesian.Index 2)) (x : Coord) :
    HasFDerivAt (fun z => mixed e α (smoothLift J i) (point z))
      (assemble (fun j => mixed e (α ++ [j]) (smoothLift J i) (point x))) x := by
  have h := ((contDiff_infty_iff_fderiv.mp
    (Composition.smooth e α (smoothLift_smooth J i))).1 (pointL x)).hasFDerivAt.comp x
      pointL.hasFDerivAt
  rw [show point = ⇑pointL from funext fun x => (pointL_eq x).symm]
  apply h.congr_fderiv
  apply dir_ext
  intro j
  rw [assemble_dir,ContinuousLinearMap.comp_apply,point_dir,Embedding.mixed_append]
  rfl

theorem liftJet_deriv (hw : α.length < 12) {x : Coord}
    (hx : x ∈ box (Plane.T w x₀-τ) T g.ref.r) :
    HasFDerivAt (liftJet J α)
      (assemble (fun j => liftJet J (α ++ [j]) x)) x := by
  obtain ⟨u,h₁,h₂⟩ := exists_between hx.1.2
  apply hasFDerivAt_of_tendstoUniformlyOn (box_open (Plane.T w x₀-τ) u g.ref.r)
    (f := fun i x => mixed e α (smoothLift J i) (point x))
    (f' := fun i x => assemble (fun j => mixed e (α ++ [j]) (smoothLift J i) (point x)))
    (g' := fun x => assemble (fun j => liftJet J (α ++ [j]) x))
    _ (fun i x _ => smoothLift_deriv J i α x)
    (fun _ h => (interior_limit J hw.le h₂).tendsto_at h)
    ⟨⟨hx.1.1,h₁⟩,hx.2⟩
  apply assemble_uniform
  intro j
  exact interior_limit J (α := α ++ [j]) (by simp only [List.length_append,List.length_singleton]; omega) h₂

theorem liftJet_within (hw : α.length < 12) {x : Coord}
    (hx : x.1 ∈ Icc (Plane.T w x₀-τ) T) :
    HasFDerivWithinAt (liftJet J α)
      (assemble (fun j => liftJet J (α ++ [j]) x))
      (Icc (Plane.T w x₀-τ) T ×ˢ (univ ×ˢ Icc (-g.ref.r) g.ref.r)) x := by
  let U := box (Plane.T w x₀-τ) T g.ref.r
  have sub : U ⊆ slab (Plane.T w x₀-τ) T := fun _ h => Ioo_subset_Icc_self h.1
  rw [← box_closure J.openTime g.ref.width]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (liftJet_deriv J hw hy).differentiableAt.differentiableWithinAt)
    (box_convex _ _ _) (box_open _ _ _)
  · intro y hy
    rw [box_closure J.openTime g.ref.width] at hy
    exact (liftJet_continuous J hw.le y hy.1).mono sub
  · have h : ContinuousOn (fun z => assemble (fun j => liftJet J (α ++ [j]) z))
        (slab (Plane.T w x₀-τ) T) := by
      apply assemble.continuous.comp_continuousOn
      exact continuousOn_pi.mpr fun j =>
        liftJet_continuous J (α := α ++ [j]) (by simp only [List.length_append,List.length_singleton]; omega)
    apply ((h x hx).mono sub).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (liftJet_deriv J hw hy).fderiv.symm


section Generic
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : List (Cartesian.Index 2) → Coord → F) {U : Set Coord} {m : ℕ}

theorem regular_of_jet (op : IsOpen U)
    (c : ∀ α : List (Cartesian.Index 2), α.length ≤ m → ContinuousOn (P α) U)
    (d : ∀ α : List (Cartesian.Index 2), α.length < m → ∀ x ∈ U,
      HasFDerivAt (P α) (assemble (fun j => P (α ++ [j]) x)) x)
    (n : ℕ) (h : α.length+n ≤ m) : ContDiffOn ℝ n (P α) U := by
  induction n generalizing α with
  | zero => exact contDiffOn_zero.mpr (c α h)
  | succ n ih =>
    have hα : α.length < m := by omega
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op]
    refine ⟨fun x hx => (d α hα x hx).differentiableAt.differentiableWithinAt,?_,?_⟩
    · intro hω
      exact False.elim (WithTop.coe_ne_top (a := (n : ℕ∞)) hω)
    · have h' : ContDiffOn ℝ n (fun x j => P (α ++ [j]) x) U :=
        contDiffOn_pi.mpr fun j => ih (α := α ++ [j])
          (by simp only [List.length_append,List.length_singleton]; omega)
      exact ((assemble (F := F)).contDiff.comp_contDiffOn h').congr fun x hx => (d α hα x hx).fderiv

theorem mixed_of_jet (op : IsOpen U)
    (d : ∀ α : List (Cartesian.Index 2), α.length < m → ∀ x ∈ U,
      HasFDerivAt (P α) (assemble (fun j => P (α ++ [j]) x)) x)
    {x : Coord} (hx : x ∈ U)
    (β : List (Cartesian.Index 2)) (h : α.length+β.length ≤ m) :
    mixed dir β (P α) x = P (α ++ β) x := by
  induction β generalizing α with
  | nil => rw [List.append_nil]; rfl
  | cons i β ih =>
    have hα : α.length < m := by simp only [List.length_cons] at h; omega
    have eq : directional dir i (P α) =ᶠ[𝓝 x] P (α ++ [i]) := by
      filter_upwards [op.mem_nhds hx] with y hy
      rw [directional,(d α hα y hy).fderiv,assemble_dir]
    rw [mixed_cons,(Germ.mixed_eventuallyEq dir β eq).eq_of_nhds,ih]
    · simp
    · simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil] at *
      omega

end Generic

theorem liftJet_regular (ht : t ∈ Ioo (Plane.T w x₀-τ) T)
    (ha : a ∈ Ioo (-g.ref.r) g.ref.r) (y : Fin 2 → ℝ) :
    ContDiffAt ℝ 1 (liftJet J []) (t,y,a) := by
  have op := box_open (Plane.T w x₀-τ) T g.ref.r
  have h := regular_of_jet (liftJet J) (α := []) (m := 12) op
    (fun _ hw => (liftJet_continuous J hw).mono (fun _ h => Ioo_subset_Icc_self h.1))
    (fun _ hw _ hx => liftJet_deriv J hw hx) 1 (by decide)
  exact h.contDiffAt (op.mem_nhds ⟨ht,mem_univ _,ha⟩)

theorem liftJet_directional (ht : t ∈ Ioo (Plane.T w x₀-τ) T)
    (ha : a ∈ Ioo (-g.ref.r) g.ref.r) (y : Fin 2 → ℝ) (i : Cartesian.Index 2) :
    directional dir i (liftJet J []) (t,y,a) = liftJet J [i] (t,y,a) := by
  rw [directional,(liftJet_deriv J (α := []) (x := (t,y,a)) (by decide)
    ⟨ht,mem_univ _,ha⟩).fderiv,assemble_dir]
  rfl

end
end Cusp.FullMixed

#print axioms Cusp.FullMixed.liftJet_regular
#print axioms Cusp.FullMixed.liftJet_directional
#print axioms Cusp.FullMixed.liftJet_within
#print axioms Cusp.FullMixed.liftJet_cell
#print axioms Cusp.FullMixed.liftJet_label
#print axioms Cusp.FullMixed.liftJet_transverse

