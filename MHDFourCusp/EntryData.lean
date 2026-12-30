import MHDFourCusp.MarkedWave

/-!
# Spatial wave estimates at time zero

We divide the initial wave by its visible factor ε before taking any
derivatives. Everything else is evaluated on the compact rectangle
[0,1] × [-1,1]. This requires no differentiation of a solution with
respect to its amplitude parameter.
-/

set_option autoImplicit false
namespace MHDFourCusp.Entry
open Filter Set Topology Wall MHD
open PlaneFlow (Below)
open PlaneRays (Background)
open scoped ContDiff
noncomputable section

variable {T : ℝ → ℝ} {U : Wall.Field State} {K : Set State} {N : ℕ} {ε b : ℝ}

/-- The initial data on a common strictly positive graph. -/
structure Datum (T : ℝ → ℝ) (U : Wall.Field State) (ε : ℝ) : Prop where
  positive : ∀ a, 0 < T a
  initial : ∀ a, U (0,a) = data ε a

theorem Datum.below (d : Datum T U ε) (a : ℝ) : Below T (0,a) := ⟨le_rfl,d.positive a⟩

theorem regular (h : Background T U b K) {p : Point} (hp : Below T p) :
    Regular mhd U p := by
  have e := h.physical p hp
  exact mhd_regular e.plane e.admissible (h.smooth p hp)
    (e.ambient.mono fun _ he => by rw [he,neg_add_cancel])

def init (j : Family) : ℕ → Point → ℝ
  | 0 => fun z => magnetosonicRow j (data z.1 z.2) (deriv Bump.ψ z.2 • seed)
  | m+1 => fun z => fderiv ℝ (init j m) z (0,1)

theorem init_smooth (j : Family) (m : ℕ) (z : Point) (hz : 0 ≤ z.1) :
    ContDiffAt ℝ ∞ (init j m) z := by
  induction m with
  | zero =>
    have hd : ContDiffAt ℝ ∞ (fun y : Point => data y.1 y.2) z :=
      contDiffAt_const.add (contDiffAt_fst.smul (profile_smooth.contDiffAt.comp z contDiffAt_snd))
    exact ((magnetosonicRow_smooth j (data_oblique hz z.2)).comp z hd).clm_apply
      ((((contDiff_infty_iff_deriv.mp Bump.smooth).2).contDiffAt.comp z
        contDiffAt_snd).smul contDiffAt_const)
  | succ m ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem init_out (j : Family) (m : ℕ) (z : Point) (hz : 1 < |z.2|) : init j m z = 0 := by
  induction m generalizing z with
  | zero => simp [init,Bump.slope_eq,Bump.outside hz.le]
  | succ m ih =>
    have he : init j m =ᶠ[𝓝 z] fun _ => 0 :=
      ((continuous_snd.abs.tendsto z).eventually (lt_mem_nhds hz)).mono fun y hy => ih y hy
    change fderiv ℝ (init j m) z (0,1) = 0
    rw [he.fderiv_eq]
    simp

theorem init_zero (j : Family) (a : ℝ) : init j 0 (0,a) = deriv (projected j) a := by
  simp [init,data,projected_deriv,projection_seed,mul_comm]

theorem Datum.spatial (d : Datum T U ε) (h : Background T U b K)
    (j : Family) (m : ℕ) (a : ℝ) (he : 0 ≤ ε) :
    Wall.spatial mhd j m U (0,a) = ε * init j m (ε,a) := by
  induction m generalizing a with
  | zero =>
    have h₁ := (h.physical _ (d.below a)).diff.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' a))
    have h₂ : HasDerivAt (fun x => U (0,x)) (ε • (deriv Bump.ψ a • seed)) a :=
      (data_hasDerivAt ε a).congr_of_eventuallyEq (Eventually.of_forall d.initial)
    have eq : fderiv ℝ U (0,a) (0,1) = ε • (deriv Bump.ψ a • seed) := h₁.unique h₂
    change magnetosonicRow j (U (0,a)) (fderiv ℝ U (0,a) (0,1)) = _
    rw [d.initial,eq,map_smul]
    rfl
  | succ m ih =>
    have h₁ := (Smooth.atPoint (smooth_spatial mhd j m) (regular h
      (d.below a))).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' a))
    have h₂ := (((init_smooth j m (ε,a) he).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_const _ ε).prodMk (hasDerivAt_id' a))).const_mul ε
    exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall ih))

structure Initial (N : ℕ) (M : ℝ) : Prop where
  pos : 0 < M
  state : ∀ a, ‖profile a‖ ≤ M
  wave : ∀ j m, m ≤ N → ∀ a, ∀ ε ∈ Icc (0:ℝ) 1, |init j m (ε,a)| ≤ M
  error : ∀ j a, ∀ ε ∈ Icc (0:ℝ) 1,
    |init j 0 (ε,a)-deriv (projected j) a| ≤ M*ε

theorem initial (N : ℕ) : ∃ M, Initial N M := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨P,hP⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    profile_smooth.continuous.continuousOn
  let f := fun (i : Family × Fin (N+1)) (z : Point) =>
    |init i.1 i.2.val z| + |fderiv ℝ (init i.1 0) z (1,0)|
  have hf (i : Family × Fin (N+1)) : ContinuousOn (f i) K := by
    intro z hz
    exact ((init_smooth _ _ z hz.1.1).continuousAt.abs.add
      ((((init_smooth _ 0 z hz.1.1).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := ((1,0) : Point)))).continuousAt.abs)).continuousWithinAt
  choose c h using fun i => hk.exists_bound_of_continuousOn (hf i)
  obtain ⟨C,hC⟩ := Finite.exists_le c
  let M := max (max P C) 1
  have hp : 0 < M := zero_lt_one.trans_le (le_max_right ..)
  have hb (i) (z) (hz : z ∈ K) : f i z ≤ M := by
    have h' := h i z hz
    rw [Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans (h'.trans ((hC i).trans
      ((le_max_right _ _).trans (le_max_left _ _))))
  refine ⟨M,hp,?_,?_,?_⟩
  · intro a
    rcases le_or_gt |a| 1 with ha|ha
    · exact (hP a (abs_le.mp ha)).trans ((le_max_left _ _).trans (le_max_left _ _))
    · simpa [profile_outside ha.le] using hp.le
  · intro i m hm a ε he
    rcases le_or_gt |a| 1 with ha|ha
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
        (hb (i,⟨m,Nat.lt_succ_of_le hm⟩) (ε,a) ⟨he,abs_le.mp ha⟩)
    · rw [init_out _ _ _ ha,abs_zero]; exact hp.le
  · intro i a ε he
    rw [← init_zero]
    rcases le_or_gt |a| 1 with ha|ha
    · have hd (s) (hs : s ∈ Icc 0 ε) := ((init_smooth i 0 (s,a) hs.1).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const _ a))
      have hd' (s) (hs : s ∈ Icc 0 ε) : ‖fderiv ℝ (init i 0) (s,a) (1,0)‖ ≤ M := by
        rw [Real.norm_eq_abs]
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans
          (hb (i,⟨0,Nat.succ_pos _⟩) (s,a) ⟨⟨hs.1,hs.2.trans he.2⟩,abs_le.mp ha⟩)
      have e := (convex_Icc 0 ε).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => (hd s hs).hasDerivWithinAt) hd' (left_mem_Icc.mpr he.1) (right_mem_Icc.mpr he.1)
      simpa [Real.norm_eq_abs,abs_of_nonneg he.1] using e
    · rw [init_out _ _ (ε,a) ha,init_out _ _ (0,a) ha,sub_self,abs_zero]
      exact mul_nonneg hp.le he.1

theorem Initial.profile {M : ℝ} (h : Initial N M) (j : Family) (a : ℝ) :
    |deriv (projected j) a| ≤ M := by
  rw [← init_zero]
  exact h.wave j 0 (Nat.zero_le _) a 0 ⟨le_rfl,zero_le_one⟩

end
end MHDFourCusp.Entry

