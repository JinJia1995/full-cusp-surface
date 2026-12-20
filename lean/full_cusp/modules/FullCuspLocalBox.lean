import FullCuspBoundary

/-!
# Physical comparison starting at a positive time

The cone speed only uses the first solution. The second solution may
take values anywhere in the state domain, since both solutions have
compact range on each closed comparison box.
-/
namespace Cusp.FullRestart
open Set Filter Cartesian FullAtlas FullBoundary Chain FullAtlas.Overlap
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Problem n E} {M : E → LocalEnergy.Form E} {ν L s : ℝ}
  {W : Set E} {R : Y n → ℝ} {p : Space n} {U V : Space n → E}

def translation (s : ℝ) (q : Space n) := q + s • e (none : Index n)

@[simp] theorem time_shift (q : Space n) (s : ℝ) :
    time n (translation s q) = time n q + s := by
  simp [translation,Cartesian.e,Cartesian.time]

@[simp] theorem shift_transverse (q : Space n) (s : ℝ) :
    transverse (translation s q) = transverse q := by
  ext j
  simp [translation,Cartesian.e,transverse]

theorem shift_equation (h : ContDiffAt ℝ 1 U (translation s p))
    (eq : equation Q.A Q.D U (translation s p)) :
    equation Q.A Q.D (U ∘ translation s) p := by
  have he : HasFDerivAt (translation s) (ContinuousLinearMap.id ℝ (Space n)) p :=
    (hasFDerivAt_id _).add_const _
  have hh := ((h.differentiableAt le_rfl).hasFDerivAt.comp p he).fderiv
  unfold equation at *
  rw [hh]
  exact eq

theorem grad_bound {Z : Set (Space n)} (cp : IsCompact Z)
    (reg : ∀ q ∈ Z, ContDiffAt ℝ 1 U q) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ q ∈ Z, ∀ j : Fin (n+1), ‖directional e (some j) U q‖ ≤ a := by
  have cont (j : Fin (n+1)) : ContinuousOn (directional e (some j) U) Z :=
    fun q h => (((reg q h).fderiv_right (m := 0) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  choose l hl using fun j => cp.exists_bound_of_continuousOn (cont j)
  obtain ⟨a,ha⟩ := (finite_range l).exists_le
  exact ⟨max a 0,le_max_right _ _,fun x hx j =>
    (hl j x hx).trans ((ha _ (mem_range_self j)).trans (le_max_left _ _))⟩

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 1200000 in
theorem slab_compare (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (hn : 1 ≤ ν) (speed : SpeedBound Q M W ν)
    {l r : Strip.Point n} (ht : 0 < time n p)
    (inside : ∀ j, l j + ν*time n p < Overlap.π j p ∧ Overlap.π j p < r j - ν*time n p)
    (good : ∀ q ∈ block l r ν (time n p),
      U q ∈ W ∧ U q ∈ Q.Ω ∧ V q ∈ Q.Ω ∧ ContDiffAt ℝ 1 U q ∧ ContDiffAt ℝ 1 V q ∧
      equation Q.A Q.D U q ∧ equation Q.A Q.D V q ∧ (time n q = 0 → U q = V q)) :
    U p = V p := by
  have hv := zero_le_one.trans hn
  let Z := block l r ν (time n p)
  have cp : IsCompact Z := compact_block hv _
  have ru (q) (hq : q ∈ Z) := (good q hq).2.2.2.1
  have rv (q) (hq : q ∈ Z) := (good q hq).2.2.2.2.1
  obtain ⟨a,ha,du⟩ := grad_bound cp ru
  obtain ⟨b,_,dv⟩ := grad_bound cp rv
  have cd : ContinuousOn U Z := fun q hq => (ru q hq).continuousAt.continuousWithinAt
  have cf : ContinuousOn V Z := fun q hq => (rv q hq).continuousAt.continuousWithinAt
  have comp := (cp.image_of_continuousOn cd).union (cp.image_of_continuousOn cf)
  have safe : U '' Z ∪ V '' Z ⊆ Q.Ω := by
    rintro _ (⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)
    · exact (good _ hq).2.1
    · exact (good _ hq).2.2.1
  obtain ⟨S,hW⟩ := physical_system sys comp safe
  obtain ⟨H,hnn,current⟩ := zeroth_current S (max a b) (ha.trans (le_max_left _ _))
  let z := fun q => U q - V q
  let Y := fun q => M (U q) (z q) (z q)
  let F := fun j q => fluxForm Q M j (U q) (z q) (z q)
  have cur (q) (hq : q ∈ Z) (_ : 0 < time n q) : Overlap.Current some ν H Y F q := by
    obtain ⟨mem,_,_,r₁,r₂,e₁,e₂,_⟩ := good _ hq
    have hu : U q ∈ S.W := by rw [hW];exact Or.inl (mem_image_of_mem _ hq)
    have hV : V q ∈ S.W := by rw [hW];exact Or.inr (mem_image_of_mem _ hq)
    obtain ⟨cy,cf',ineq⟩ := current U V q r₁ r₂ hu hV
      (coef_equation (P := Q) e₁) (coef_equation (P := Q) e₂)
      (fun j => (du q hq j).trans (le_max_left _ _))
      (fun j => (dv q hq j).trans (le_max_right _ _))
    have ny := (mul_nonneg S.pos.le (sq_nonneg _)).trans (S.metric _ hu (z q)).1
    exact ⟨cy,cf',ny,fun j => speed j _ mem _,ineq⟩
  have cont : ContinuousOn Y Z := by
    have cm : ContinuousOn (M ∘ U) Z :=
      (show ContinuousOn M Q.Ω from fun v hv =>
        (sys.metric _ hv).continuousAt.continuousWithinAt).comp cd fun q hq => (good q hq).2.1
    exact (cm.clm_apply (cd.sub cf)).clm_apply (cd.sub cf)
  have initial (x) (hx : x ∈ Z) (htx : time n x = 0) : Y x = 0 := by
    have eq := (good x hx).2.2.2.2.2.2.2 htx
    simp [Y,z,eq]
  have vanish := zero_density ht hv hnn
    (fun j => (inside j).1.trans (inside j).2) spatial_single cur cont initial p rfl inside
  have hp : p ∈ Z := ⟨⟨ht.le,le_rfl⟩,fun j => ⟨(inside j).1.le,(inside j).2.le⟩⟩
  by_contra hne
  exact (sys.positive _ (good p hp).2.1 _ (sub_ne_zero.mpr hne)).ne' vanish

end
end Cusp.FullRestart
