import MHDFourCusp.GeneralGraphLimit

/-!
# Strictly advancing a single physical plateau

The bump has fixed physical width and height, independent of ε.
The exterior of the moving graph stays below the old roof and
advances strictly. Every earlier stage is therefore interior to
the terminal stage, even off the selected plateau. No ordering
between the four target times is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open Regional (Paths interpolate paths_interpolate deriv_flat_of_tail)
open PlaneFlow (Slope)
open scoped ContDiff

variable {δ w k c t s u : ℝ} {R g : ℝ → ℝ}

theorem bump_exists (hd : 0 < δ) (hw : 0 < w) :
    ∃ k > w, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Slope g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 2*δ) ∧
      (∀ x, |x| ≤ w → g x = 2*δ) ∧ (∀ x, k ≤ |x| → g x = 0) := by
  obtain ⟨g,hg⟩ := PlaneRoof.smooth_graph (T := fun _ : Unit => 2*δ)
    (X := fun _ => (0:ℝ)) (b := 0) (L := 2*δ)
    (show 0 < 2*w by positivity) (fun i j h => (h (Subsingleton.elim i j)).elim)
    (fun _ => by positivity) (fun _ => le_rfl)
  obtain ⟨D,ht⟩ := hg.tail
  refine ⟨max D (w+1),(lt_add_one w).trans_le (le_max_right _ _),g,hg.smooth,
    hg.slope,hg.bounds,?_,fun x hx => ht x ((le_max_left _ _).trans hx)⟩
  intro x hx
  exact hg.plateau () x (by rw [sub_zero]; linarith only [hx])

def raised (R g : ℝ → ℝ) (c δ s x : ℝ) := R x - δ + s*(δ+g (x-c))

theorem raised_slope (hs : Slope R) (hg : Slope g) (hn : ∀ x, 0 ≤ g x)
    (flat : ∀ x, |x-c| ≤ k → R x = t)
    (tail : ∀ x, k ≤ |x| → g x = 0) :
    Slope (fun x => R x + g (x-c)) := by
  intro x y
  dsimp only
  by_cases hx : k ≤ |x-c|
  · rw [tail _ hx]
    linarith only [hs x y,hn (y-c)]
  have hR := flat x (not_le.mp hx).le
  have h₁ := abs_lt.mp (not_le.mp hx)
  rw [hR]
  by_cases hy : |y-c| ≤ k
  · rw [flat y hy,add_sub_add_left_eq_sub]
    simpa only [sub_sub_sub_cancel_right] using hg (x-c) (y-c)
  rw [tail _ (not_le.mp hy).le,add_zero]
  have edge (e : ℝ) (he : |e-c| = k) (h : |x-e|+|e-y| = |x-y|) :
      t + g (x-c) - R y ≤ 1/2 * |x-y| := by
    have h₂ := hg (x-c) (e-c)
    rw [tail _ he.ge,sub_zero,sub_sub_sub_cancel_right] at h₂
    have h₃ := hs e y
    rw [flat e he.le] at h₃
    linarith only [h₂,h₃,h]
  have hk := (abs_nonneg _).trans_lt (not_le.mp hx)
  rcases lt_abs.mp (not_le.mp hy) with h|h
  · apply edge (c+k)
    · rw [add_sub_cancel_left,abs_of_pos hk]
    rw [abs_of_nonpos (by linarith : x-(c+k) ≤ 0),
      abs_of_nonpos (by linarith : c+k-y ≤ 0),abs_of_nonpos (by linarith : x-y ≤ 0)]
    ring
  · apply edge (c-k)
    · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hk]
    rw [abs_of_nonneg (by linarith : 0 ≤ x-(c-k)),
      abs_of_nonneg (by linarith : 0 ≤ c-k-y),abs_of_nonneg (by linarith : 0 ≤ x-y)]
    ring

theorem raised_paths (hR : ContDiff ℝ ∞ R) (hs : Slope R) (hp : ∀ x, δ < R x)
    (ht : ∃ D l : ℝ, ∀ x, D ≤ |x| → R x = l)
    (flat : ∀ x, |x-c| ≤ k → R x = t)
    (hd : 0 < δ) (hg : ContDiff ℝ ∞ g) (hgs : Slope g)
    (hn : ∀ x, 0 ≤ g x) (tail : ∀ x, k ≤ |x| → g x = 0) :
    ∃ D H M, 0 < H ∧ 0 < M ∧ Paths (raised R g c δ) D H M := by
  let R₀ := fun x => R x - δ
  let R₁ := fun x => R x + g (x-c)
  have he : raised R g c δ = interpolate R₀ R₁ := by
    funext s x
    unfold raised interpolate R₀ R₁
    ring
  have hv : Slope R₀ := by
    intro x y
    change R x - δ - (R y - δ) ≤ _
    rw [sub_sub_sub_cancel_right]
    exact hs x y
  obtain ⟨D,l,hD⟩ := ht
  let B := max D (k+|c|)
  have h₀ (x) (hx : B ≤ |x|) : R₀ x = l - δ := by
    unfold R₀
    rw [hD _ ((le_max_left _ _).trans hx)]
  have h₁ (x) (hx : B ≤ |x|) : R₁ x = l := by
    have aux := abs_sub_le x c 0
    rw [sub_zero,sub_zero] at aux
    have lo : k+|c| ≤ |x| := (le_max_right _ _).trans hx
    unfold R₁
    rw [hD _ ((le_max_left _ _).trans hx),tail _ (by linarith only [aux,lo]),add_zero]
  rw [he]
  refine ⟨B+1,paths_interpolate (hR.sub contDiff_const)
    (hR.add (hg.comp (contDiff_id.sub contDiff_const))) hv (raised_slope hs hgs hn flat tail)
    (deriv_flat_of_tail h₀) (deriv_flat_of_tail h₁) (fun x => sub_pos.mpr (hp x))
    (fun x => add_pos_of_pos_of_nonneg (hd.trans (hp x)) (hn _))⟩

theorem raised_strict (hd : 0 < δ) (hn : ∀ x, 0 ≤ g x)
    (hs : s < u) (x : ℝ) : raised R g c δ s x < raised R g c δ u x :=
  add_lt_add_left (mul_lt_mul_of_pos_right hs (add_pos_of_pos_of_nonneg hd (hn _))) _

theorem raised_start (hu : ∀ x, g x ≤ 2*δ) (R : ℝ → ℝ) (c x : ℝ) :
    raised R g c δ (1/3) x ≤ R x := by
  unfold raised
  linarith only [hu (x-c)]

theorem raised_upper (hd : 0 < δ) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 2*δ)
    (hs : s ≤ 1) (R : ℝ → ℝ) (c x : ℝ) : raised R g c δ s x ≤ R x + 2*δ := by
  have hw := mul_le_of_le_one_left (add_nonneg hd.le (hb (x-c)).1) hs
  unfold raised
  linarith only [hw,(hb (x-c)).2]

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.raised_paths
