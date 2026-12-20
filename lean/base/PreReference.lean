import PreEquation
import PreLabel
import PreSlab

/-!
# The first reference field from the prescribed plane wave

The inverse of the characteristic map is evaluated at a smooth time
coordinate equal to the physical time near the closed slab. We use the
inverse once in the equation and once on the entrance trajectories.
The latter identity holds for nearby times as required by the graph
construction.
-/
namespace Cusp.Reg
open Set Filter Frame Normal SimpleWave Strip
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ α h : ℝ} {K : Set (Q ι E)} {ref : Reference b f w x₀ K}

theorem plane_track (wave : Datum b A f w x₀) (ref : Reference b f w x₀ K)
    (θ l : D →L[ℝ] ℝ) (ha : 0 < α) (upper : ∀ x, α * deriv w x ≤ 1)
    (hh : h ∈ Ico 0 (Plane.T w x₀)) (i j : ℝ) :
    ref.TrackTrace θ l (f ∘ preLabel w x₀ α h θ l) h i j := by
  have germ := preTime_germ ha hh (right_mem_Icc.mpr hh.1)
  filter_upwards [germ] with s hs
  intro u _ x time pos
  have inv := pre_inverse wave.compression ha upper (preTime_range ha hh s)
  change preTime α (Plane.T w x₀) h s = s at hs
  rw [hs] at inv
  have value : l x = Plane.X w s (ref.ξ u) := pos
  rw [Function.comp_apply,preLabel,time,hs,value,Function.leftInverse_invFun inv.1.1]

variable [CompleteSpace D]

theorem pre_reference (wave : Datum b A f w x₀)
    (ax : Axes e t a y θ l lo up ref.r) (ha : 0 < α) (upper : ∀ x, α * deriv w x ≤ 1)
    (hh : h ∈ Ico 0 (Plane.T w x₀))
    {pre : Region e t (Axes.origin e t) ax.L E k N L}
    (start : pre.start = 0) (stop : pre.stop = h) (eqn : pre.Compatible a y b A) :
    let V := f ∘ preLabel w x₀ α h θ l
    pre.Cauchy (f ∘ l) V ∧
    Cone.Transverse pre.lo pre.up (Axes.origin e t) ax.L ax.k pre.start pre.stop V V := by
  intro V
  let q := preLabel w x₀ α h θ l
  have smooth := preLabel_smooth θ l wave.speed wave.compression ha upper hh
  have clock (s : ℝ) (z : Point n) :
      θ (Axes.origin e t s + ax.L z) = s := by
    simp [Axes.origin,ax.time,ax.horizontal]
  refine ⟨⟨wave.smooth.comp smooth,?_,?_⟩,
    longitudinal_period ax _ _ _ _ V (fun x y ht hl => by simp only [V,Function.comp_apply,
      preLabel,ht,hl])⟩
  · intro s hs z
    rw [start,stop] at hs
    let x := liftCell pre.lo pre.up (Axes.origin e t) ax.L s z
    have hx : θ x ∈ Icc 0 h := (clock s z).symm ▸ hs
    have time : θ x ∈ Ioo (-α) (Plane.T w x₀) :=
      ⟨(neg_neg_of_pos ha).trans_le hx.1,hx.2.trans_lt hh.2⟩
    exact eqn.plane ax wave smooth (preLabel_germ θ l wave.compression ha upper hh hx)
      ((pre_inverse wave.compression ha upper time).2 (q x))
  · intro z _
    let x := Axes.origin e t pre.start + ax.L z
    have zero : θ x = 0 := (clock pre.start z).trans start
    have hx : θ x ∈ Icc 0 h := zero.symm ▸ left_mem_Icc.mpr hh.1
    have root : Plane.X w (θ x) (q x) = l x :=
      (preLabel_germ θ l wave.compression ha upper hh hx).eq_of_nhds
    have label : q x = l x := by simpa [zero,Plane.X] using root
    exact congrArg f label

end Cusp.Reg
