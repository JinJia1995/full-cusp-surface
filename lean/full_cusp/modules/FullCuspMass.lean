import FullCuspFoliation
import FullCuspScaled

/-!
# Linear vanishing of the minimum spacing

At fixed transverse position expand the spacing in time at the terminal
label. The time derivative is Lipschitz uniformly over the family of cuts.
Replacing the terminal label by the current minimizer costs only a
quadratic error because the spacing is stationary at the minimizer.
-/

namespace Cusp.FullAtlas.Cuts.Geometry
noncomputable section
open Set Filter Cartesian Chain FullSine FullMixed
open scoped Topology ContDiff

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : Geometry g) (h : g.Covered)
  {f : ι → FullSine.X → ℝ} {K t : ℝ} {y : Y 2}

/-- The coefficient is minus the physical time derivative of the
spacing at the fixed contact label, taken from within the strip. -/
def MassExpansion (D : ℝ) : Prop :=
  0 < D ∧ ∀ y, ∃ c : ℝ, G.a ≤ c ∧ c ≤ G.B ∧
    HasDerivWithinAt (fun t => pos h 1 t y ((chart h).center y)) (-c)
      (Iic (T h y)) (T h y) ∧
    ∀ t ∈ last h y, |G.mass h y t - c*(T h y-t)| ≤ D*(T h y-t)^2

variable {h}

theorem freeze_error (ht : t ∈ last h y) :
    |G.mass h y t - pos h 1 t y ((chart h).center y)| ≤
      G.K/2*(g.C/G.k)^2*(T h y-t)^2 := by
  have endp := final_mem h y
  have lip := G.A_lip endp ht
  have hs := G.closed_label endp
  have q := ((G.strip (pick h y)).quadratic (y := y) (early h y t ht) hs).2
  have side : G.mass h y t ≤ pos h 1 t y (G.A h y (T h y)) := (G.minimal ht hs).1
  rw [← G.end_label,abs_of_nonpos (sub_nonpos.mpr side),neg_sub,
    G.spacing_formula ht hs,G.mass_eq ht]
  apply (sub_le_iff_le_add'.mpr q).trans
  have bound := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) lip 2) (half_pos (G.K_pos h)).le
  rw [sq_abs,mul_pow,sq_abs,← mul_assoc] at bound
  exact bound

private theorem fixed_error {F F' : ℝ → ℝ} {t T : ℝ} (hK : 0 < K)
    (ord : t ≤ T) (zero : F T = 0)
    (diff : ∀ u ∈ Icc t T, HasDerivAt F (F' u) u)
    (lip : ∀ u ∈ Icc t T, |F' u - F' T| ≤ K*|u-T|) :
    |F t - (-F' T)*(T-t)| ≤ K*(T-t)^2 := by
  let R := fun u => F u - F' T*(u-T)
  have der (u : ℝ) (hu : u ∈ Icc t T) : HasDerivAt R (F' u - F' T) u := by
    simpa only [mul_one] using (diff u hu).sub (((hasDerivAt_id' u).sub_const T).const_mul (F' T))
  have bd (u : ℝ) (hu : u ∈ Icc t T) : ‖deriv R u‖ ≤ K*(T-t) := by
    rw [(der u hu).deriv,Real.norm_eq_abs]
    apply (lip u hu).trans
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hu.1 T) hK.le
  have est := (convex_Icc t T).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (der u hu).differentiableAt) bd (right_mem_Icc.mpr ord) (left_mem_Icc.mpr ord)
  have eq : R T = 0 := by simp [R,zero]
  rw [eq,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm t T,
    abs_of_nonneg (sub_nonneg.mpr ord),mul_assoc,← sq] at est
  rw [show -F' T*(T-t) = F' T*(t-T) by ring]
  exact est

theorem mass_of_jet (h : g.Covered) (hK : 0 < K) (jet : Jet g f 12 K)
    (eq : ∀ i y, ∀ t ∈ Icc g.b (g.H i y), ∀ a ∈ Ioo (-g.R) g.R,
      f i (t,y,a) = g.P i 1 t y a) :
    G.MassExpansion h (K + G.K/2*(g.C/G.k)^2) := by
  refine ⟨add_pos_of_pos_of_nonneg hK (mul_nonneg (half_pos (G.K_pos h)).le (sq_nonneg _)),?_⟩
  intro y
  let i := pick h y
  let a := (chart h).center y
  let F := fun u : ℝ => f i (u,y,a)
  let F' := fun u : ℝ => mixed dir [none] (f i) (u,y,a)
  have ha : a ∈ Ioo (-g.R) g.R := (chart h).inside y
  have hs : a ∈ Icc (-G.r) G.r := by
    unfold a
    rw [← G.end_label]
    exact G.closed_label (final_mem h y)
  have endp : T h y ∈ Icc g.b (g.H i y) := early h y _ (final_mem h y)
  have deriv (u : ℝ) (hu : u ∈ Icc g.b (g.H i y)) : HasDerivAt F (F' u) u := by
    have line : HasDerivAt (fun z => (z,y,a)) (dir none) u :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact ((jet i y u hu a ha).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ line
  have agree (u : ℝ) (hu : u ∈ Icc g.b (g.H i y)) : pos h 1 u y a = F u :=
    (pos_eq h _ _ _ hu _ (Ioo_subset_Icc_self ha)).trans (eq _ _ _ hu _ ha).symm
  have zero : F (T h y) = 0 := (agree _ endp).symm.trans ((chart h).zero y)
  have lim := (hasDerivAt_iff_tendsto_slope.mp (deriv _ endp)).mono_left
    (nhdsLT_le_nhdsNE _)
  have bounds : ∀ᶠ u in 𝓝[<] (T h y), slope F (T h y) u ∈ Icc (-G.B) (-G.a) := by
    filter_upwards [Ioo_mem_nhdsLT (show g.b < T h y from g.high' i y)] with u hu
    have inc : G.a*(T h y-u) ≤ g.P i 1 u y a - g.P i 1 (T h y) y a ∧
        g.P i 1 u y a - g.P i 1 (T h y) y a ≤ G.B*(T h y-u) :=
      (G.strip i).increment (Ioo_subset_Icc_self hu) endp hu.2.le hs
    rw [slope_def_field,mem_Icc,le_div_iff_of_neg (sub_neg.mpr hu.2),
      div_le_iff_of_neg (sub_neg.mpr hu.2)]
    unfold F
    rw [eq _ _ _ (Ioo_subset_Icc_self hu) _ ha,eq _ _ _ endp _ ha]
    constructor <;> linarith only [inc.1,inc.2]
  refine ⟨-F' (T h y),?_,?_,?_,?_⟩
  · exact le_neg.mpr (le_of_tendsto lim (bounds.mono fun _ hu => hu.2))
  · exact neg_le.mpr (ge_of_tendsto lim (bounds.mono fun _ hu => hu.1))
  · rw [neg_neg]
    apply (deriv _ endp).hasDerivWithinAt.congr_of_eventuallyEq _ (agree _ endp)
    filter_upwards [Icc_mem_nhdsLE (show g.b < T h y from g.high' i y)] with u hu
    exact agree _ hu
  · intro t ht
    have sub : Icc t (T h y) ⊆ Icc g.b (g.H i y) :=
      Icc_subset_Icc (early h y _ ht).1 endp.2
    have rem := fixed_error (F := F) (F' := F') hK ht.2 zero
      (fun u hu => deriv u (sub hu))
      (fun u hu => jet.time_lip (α := [none]) (by decide) i y ha (sub hu) endp)
    rw [← agree t (early h y _ ht)] at rem
    rw [add_mul,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add (G.freeze_error ht) rem)

end
end Cusp.FullAtlas.Cuts.Geometry

namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullCurrent FullAtlas.Cuts FullBoundary SimpleWave
open FullMixed FullAtlas Chain Branch FullSine
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {K ν C : ℝ}

theorem Foliation.mass_expansion (s : Foliation b J K ν C)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (hK : 0 < K) (G : Geometry s.k) :
    G.MassExpansion s.covered (K + G.K/2*(C/G.k)^2) := by
  have result := G.mass_of_jet s.covered hK s.jbound (by
    intro i y t ht a _
    rw [s.matchData.pos]
    exact (s.c i).Jphys_eq (s.m i) hτ hT s.narrow y t (s.matchData.ambient y i t ht) a)
  simpa only [s.chartBound] using result

end
end Cusp.FullClock

#print axioms Cusp.FullClock.Foliation.mass_expansion
