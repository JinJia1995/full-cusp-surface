import MHDFourCusp.GeneralInitialSpatial

/-!
# Common bounds for all physical initial jets

The longitudinal support radius D and the number of derivatives enter
the constants. The amplitude, field, profile and development are chosen
afterwards. The bounds are on the entire line.
-/

set_option autoImplicit false
set_option maxHeartbeats 470000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open Wall (mhd spatial)
open scoped ContDiff

variable {A E : Type*} [TopologicalSpace A] [CompactSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ}

theorem LabelJets.bound {f : A → ℝ → E} (hf : LabelJets f)
    (hs : ∀ p x, D < |x| → f p x = 0) (N : ℕ) :
    ∀ᶠ C : ℝ in atTop, ∀ m ≤ N, ∀ p x, ‖iteratedDeriv m (f p) x‖ ≤ C := by
  apply (eventually_all_finite (finite_Iic N)).mpr
  intro m _
  obtain ⟨c,hc⟩ := (isCompact_univ.prod (isCompact_Icc (a := -D) (b := D)))
    |>.exists_bound_of_continuousOn (hf.2 m).continuousOn
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop (0:ℝ)] with C hC h₀
  intro p x
  rcases le_or_gt |x| D with h|h
  · exact (hc (p,x) ⟨mem_univ _,abs_le.mp h⟩).trans hC
  have he : f p =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuousAt_const.eventually_lt continuousAt_id.abs h] with y hy
    exact hs p y hy
  have hz (k : ℕ) : iteratedDeriv k (fun _ : ℝ => (0:E)) = fun _ => 0 := by
    induction k with
    | zero => rw [iteratedDeriv_zero]
    | succ k ih => rw [iteratedDeriv_succ,ih,deriv_const']
  rw [he.iteratedDeriv_eq,hz,norm_zero]
  exact h₀

variable {b : A → ℝ} {φ : A → ℝ → State}

theorem small_profile (hb : ∀ p, b p ∈ fields) (hf : LabelJets φ)
    (hs : ∀ p x, D < |x| → φ p x = 0) :
    ∃ e > (0:ℝ), ∀ p ε, ε ∈ Icc 0 e → ∀ x, data (b p) (φ p) ε x ∈ zone := by
  obtain ⟨r,hr,_,_,hz⟩ := uniform_zone
  obtain ⟨C,h⟩ := (hf.bound hs 0).exists
  obtain ⟨e,he,he'⟩ := exists_pos_mul_lt hr C
  refine ⟨e,he,?_⟩
  intro p ε hε x
  apply hz (b p) (hb p)
  rw [Metric.mem_closedBall,dist_eq_norm,data,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hε.1]
  have hv := h 0 le_rfl p x
  rw [iteratedDeriv_zero] at hv
  exact (mul_le_mul hε.2 hv (norm_nonneg _) (hε.1.trans hε.2)).trans
    (by simpa only [mul_comm] using he'.le)

theorem initial_bounds (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) (N : ℕ) :
    ∃ M > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p,
      (∀ x, ‖φ p x‖ ≤ M) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ x, data (b p) (φ p) (s*ε) x ∈ zone) ∧
      ∀ i m, m ≤ N → ∀ x,
        |iteratedDeriv m (deriv (projection (b p) (φ p) i)) x| ≤ M ∧
        |iteratedDeriv m (initialShift (b p) (φ p) i) x| ≤ M ∧
        |iteratedDeriv m (modeTail (b p) (φ p) ε i) x| ≤ M := by
  have hj := profile_jets h hf
  obtain ⟨e,he,hz⟩ := small_profile hb hj hs
  let Z := A × Icc (0:ℝ) e
  have hp : Continuous (fun z : Z => z.1) := continuous_fst
  have ha : Continuous (fun z : Z => (z.2:ℝ)) := continuous_subtype_val.comp continuous_snd
  have hg (z : Z) (s : ℝ) (h₁ : s ∈ Icc (0:ℝ) 1) (x : ℝ) :
      data (b z.1) (φ z.1) (s*(z.2:ℝ)) x ∈ zone :=
    hz z.1 _ ⟨mul_nonneg h₁.1 z.2.property.1,
      (mul_le_of_le_one_left z.2.property.1 h₁.2).trans z.2.property.2⟩ x
  have hall : ∀ᶠ M : ℝ in atTop, ∀ i m, m ≤ N → ∀ z : Z, ∀ x,
      |iteratedDeriv m (deriv (projection (b z.1) (φ z.1) i)) x| ≤ M ∧
      |iteratedDeriv m (initialShift (b z.1) (φ z.1) i) x| ≤ M ∧
      |iteratedDeriv m (modeTail (b z.1) (φ z.1) z.2 i) x| ≤ M := by
    apply eventually_all.mpr
    intro i
    have h₁ := (projection_jets hb hc hj i).slope.bound (D := D)
      (fun p _ hx => slope_zero (hs p) (b p) i hx) N
    have h₂ := (initialShift_jets hb hc hj i).bound (D := D)
      (fun p x hx => by simp [initialShift,hs p x hx]) N
    have hr := modeTail_jets (hc.comp hp) ha (hj.param hp)
      (fun z s h₁ x => (hg z s h₁ x).1) i
    have h₃ := hr.bound (D := D)
      (fun z x hx => by simp [modeTail,modeBend,Function.comp_apply,hs z.1 x hx]) N
    filter_upwards [h₁,h₂,h₃] with M hm hM hM'
    intro m hmn z x
    simp only [← Real.norm_eq_abs]
    exact ⟨hm m hmn z.1 x,hM m hmn z.1 x,hM' m hmn z x⟩
  obtain ⟨M,hM,hφ,hw⟩ := ((eventually_gt_atTop (0:ℝ)).and ((hj.bound hs 0).and hall)).exists
  refine ⟨M,hM,?_⟩
  filter_upwards [Ioo_mem_nhdsGT he] with ε hε
  intro p
  let z : Z := (p,⟨ε,hε.1.le,hε.2.le⟩)
  exact ⟨fun x => by simpa using hφ 0 le_rfl p x,hg z,fun i m hm => hw i m hm z⟩

end MHDFourCusp.MHD.General
end
