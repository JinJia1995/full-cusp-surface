import PreInverse
import PreTime
import OuterInverse

/-!
# The physical label before first compression

The time change keeps every characteristic map invertible. At a given
physical point the positive derivative gives a smooth local inverse.
Injectivity identifies this inverse with the chosen label. Near the
closed time interval the time change is the identity, so the label
solves the original characteristic equation there.
-/
namespace Cusp.SimpleWave
open Set Filter Plane
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {w : ℝ → ℝ} {x₀ b h : ℝ}

def preLabel (w : ℝ → ℝ) (x₀ b h : ℝ) (θ l : D →L[ℝ] ℝ) (x : D) : ℝ :=
  Function.invFun (Plane.X w (preTime b (Plane.T w x₀) h (θ x))) (l x)

theorem preLabel_smooth [CompleteSpace D] (θ l : D →L[ℝ] ℝ)
    (hw : ContDiff ℝ ∞ w) (wave : Plane.Compression w x₀) (hb : 0 < b)
    (upper : ∀ x, b * deriv w x ≤ 1) (hh : h ∈ Ico 0 (Plane.T w x₀)) :
    ContDiff ℝ ∞ (preLabel w x₀ b h θ l) := by
  let τ := preTime b (Plane.T w x₀) h ∘ θ
  let F := fun z : D => Plane.X w (τ z)
  let q := preLabel w x₀ b h θ l
  have inv (z : D) : Function.Bijective (F z) ∧ ∀ p, 0 < 1 + τ z * deriv w p :=
    pre_inverse wave hb upper (preTime_range hb hh (θ z))
  have root (z : D) : F z (q z) = l z :=
    Function.rightInverse_invFun (inv z).1.2 (l z)
  have time : ContDiff ℝ ∞ τ := (preTime_smooth b (Plane.T w x₀) h).comp θ.contDiff
  have smooth : ContDiff ℝ ∞ (Function.uncurry F) :=
    contDiff_snd.add ((time.comp contDiff_fst).mul (hw.comp contDiff_snd))
  refine contDiff_iff_contDiffAt.mpr ?_
  intro x
  obtain ⟨g,hg,_,eq⟩ := FromGraph.level_section (p := F) (l := l) (x := x) (Φ₀ := q x)
    smooth.contDiffAt (wave.hasDerivAt_X (τ x) (q x)) ((inv x).2 (q x)).ne' (root x)
  apply hg.congr_of_eventuallyEq
  filter_upwards [eq] with z hz
  exact (inv z).1.1 ((root z).trans hz.symm)

theorem preLabel_germ (θ l : D →L[ℝ] ℝ)
    (wave : Plane.Compression w x₀) (hb : 0 < b)
    (upper : ∀ x, b * deriv w x ≤ 1) (hh : h ∈ Ico 0 (Plane.T w x₀))
    {x : D} (hx : θ x ∈ Icc 0 h) :
    (fun z => Plane.X w (θ z) (preLabel w x₀ b h θ l z)) =ᶠ[𝓝 x] l := by
  filter_upwards [(θ.continuous.tendsto x).eventually (preTime_germ hb hh hx)] with z hz
  change preTime b (Plane.T w x₀) h (θ z) = θ z at hz
  have inv := pre_inverse wave hb upper (preTime_range hb hh (θ z))
  have root := Function.rightInverse_invFun inv.1.2 (l z)
  change Plane.X w (preTime b (Plane.T w x₀) h (θ z)) (preLabel w x₀ b h θ l z) = l z at root
  rwa [hz] at root

end
end Cusp.SimpleWave
