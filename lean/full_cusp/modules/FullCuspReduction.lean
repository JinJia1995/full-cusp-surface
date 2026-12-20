import FullCuspSchur

/-!
# The coverage criterion using only unreduced spacing derivatives

The flat time and the raw spacing estimate provide the comparison
window. Every tilted problem is known to have a zero somewhere on
its own top. Neither a time function for individual transverse
positions nor derivatives of its minimizers enter the hypotheses.

Use the centered sine chart on the top of each clock. The function J
in the last hypothesis is the ambient spacing before minimizing in
the label. It agrees with the physical-cut spacing on the central
sine chart. Values off the top are used for two derivatives only.
-/
namespace Cusp.FullAtlas.Cuts
noncomputable section
open Set Filter FullCover FullLeaves FullSchur
open scoped Topology

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} {G : Geometry g}

theorem Geometry.minimum_eq (G : Geometry g) (i : ι) (y : Angles)
    {J : Well.Space × ℝ → ℝ} {z : Well.Space}
    (cv : ConvexFiber J G.r G.k z)
    (agree : ∀ x ∈ Icc (-G.r) G.r, J (z,x) = g.P i 1 (g.H i y) y x) :
    FullSchur.minimum J G.r z = G.reduced i y (g.H i y) := by
  have live := (G.strip i).top_mem y
  have mem := cv.mem
  have inner : FullSchur.pick J G.r z ∈ Ioo (-G.r) G.r := cv.spec.1
  have id : (fun a => J (z,a)) =ᶠ[𝓝 (FullSchur.pick J G.r z)] g.P i 1 (g.H i y) y := by
    filter_upwards [isOpen_Ioo.mem_nhds inner] with a ha
    exact agree a (Ioo_subset_Icc_self ha)
  have eq := ((cv.first _ mem).congr_of_eventuallyEq id.symm).unique
    (g.pjet i 1 (by decide) y _ live _ (G.restrict mem))
  have root : g.P i 2 (g.H i y) y (FullSchur.pick J G.r z) = 0 := eq.symm.trans cv.root
  have label := ((G.strip i).A_root live).2.2 _ mem root
  change J (z,FullSchur.pick J G.r z) = g.P i 1 (g.H i y) y ((G.strip i).A (g.H i y) y)
  rw [agree _ mem,label]
  rfl

/-- Quantitative input at a single terminal sine coordinate.
The common label strip makes strict convexity stable on a small
open neighborhood of that point. -/
structure TopTest (G : Geometry g) (J : Well.Space × ℝ → ℝ)
    (z : Well.Space) (K δ μ : ℝ) : Prop where
  convex : ∀ᶠ u in 𝓝 z, ConvexFiber J G.r G.k u
  nonneg : ∀ x ∈ Icc (-G.r) G.r, 0 ≤ J (z,x)
  time : ∀ x ∈ Icc (-G.r) G.r, fderiv ℝ J (z,x) (Well.axis,0) ≤ -μ
  bounds : ∀ x ∈ Icc (-G.r) G.r, RawBlocks (hess J (z,x)) K δ

structure RawClocks (h : PlaneControl G) where
  κ : ℝ
  μ : ℝ
  K : ℝ
  δ : ℝ
  η : ℝ
  radius : 0 < κ
  small : κ ≤ 1/12
  narrow : h.width*h.ε < h.Tf*κ/20
  rate : 0 < μ
  nonnegative : 0 ≤ δ
  mixed : δ ≤ K
  budget : 2 * ((K*loss G.k K)*(9*h.finish*κ)^2 +
    2*(δ*loss G.k K)*(9*h.finish*κ) + δ*loss G.k K) ≤ η
  error : η < μ*(h.Tf/2)*κ
  cut : Angles → Slope → ι
  move : Angles → Angles → Angles
  origin : ∀ y, move y 0 = y
  s : Angles → Slope → ℝ
  clock : ∀ y p, ‖p‖ ≤ κ → ∀ z,
    g.H (cut y p) (move y z) = height (qCos κ) vSin (s y) p z
  touch : ∀ y p, ‖p‖ ≤ κ → ∃ z, (∀ i, |z i| ≤ Real.pi) ∧
    ∃ x ∈ Ioo (-g.R) g.R, g.P (cut y p) 1
      (g.H (cut y p) (move y z)) (move y z) x = 0
  raw : ∀ y p, ‖p‖ ≤ κ → ∃ J : Well.Space × ℝ → ℝ,
    (∀ z : Angles, (∀ i, 1/5 ≤ Real.cos (z i)) → ∀ x ∈ Icc (-G.r) G.r,
       J ((g.H (cut y p) (move y z),Well.coords z),x) =
         g.P (cut y p) 1 (g.H (cut y p) (move y z)) (move y z) x) ∧
    ∀ z, Well.inWell z → TopTest G J (Well.point κ (s y p) p z) K δ μ

namespace RawClocks

variable {h : PlaneControl G} (t : RawClocks h)

theorem at_center (y : Angles) (p : Slope) (hp : ‖p‖ ≤ t.κ) :
    g.H (t.cut y p) y = t.s y p := by
  have eq := t.clock y p hp 0
  simpa [t.origin,height,FullCover.rate,qCos,FullCover.dot] using eq

theorem clock_time (y : Angles) (p : Slope) (hp : ‖p‖ ≤ t.κ) :
    0 < t.s y p ∧ t.s y p ≤ h.finish := by
  rw [← t.at_center y p hp]
  exact ⟨g.start.trans (g.high' _ _),h.upper _ _⟩

theorem test_bound (y : Angles) (p : Slope) (hp : ‖p‖ ≤ t.κ) :
    2 * ((t.K*loss G.k t.K)*(9*t.s y p*t.κ)^2 +
      2*(t.δ*loss G.k t.K)*(9*t.s y p*t.κ) + t.δ*loss G.k t.K) ≤ t.η := by
  obtain ⟨pos,upper⟩ := t.clock_time y p hp
  have r₁ : 0 ≤ 9*t.s y p*t.κ := mul_nonneg (by positivity) t.radius.le
  have r₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left upper (by norm_num : (0 : ℝ) ≤ 9)) t.radius.le
  have nn := t.nonnegative.trans t.mixed
  have loss' : 0 ≤ loss G.k t.K := add_nonneg zero_le_one (div_nonneg nn G.convex.le)
  have sq := pow_le_pow_left₀ r₁ r₂ 2
  have top := mul_le_mul_of_nonneg_left sq (mul_nonneg nn loss')
  have mixed := mul_le_mul_of_nonneg_left r₂
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg t.nonnegative loss'))
  linarith only [top,mixed,t.budget]

def clockData : ClockData G where
  κ := t.κ
  lo := h.Tf
  hi := h.finish
  μ := t.μ
  η := t.η
  radius := t.radius
  small := t.small
  positive := g.start.trans ((g.high' h.base 0).trans_eq (h.flat _))
  order := h.ordered
  narrow := h.narrow t.narrow
  rate := t.rate
  error := t.error
  base := h.base
  flat := h.flat
  slack := h.slack
  cut := t.cut
  move := t.move
  origin := t.origin
  s := t.s
  clock := t.clock
  touch := t.touch
  jets := by
    intro y p hp
    obtain ⟨J,chart,test⟩ := t.raw y p hp
    refine ⟨FullSchur.minimum J G.r,?_,?_,?_⟩
    · intro z hz
      have cv := (test (Well.coords z) (Well.inside hz)).convex.self_of_nhds
      rw [Well.point,Well.height_eq _ _ _ hz,← t.clock y p hp z] at cv
      exact G.minimum_eq _ _ cv (chart z hz)
    · intro z hz
      have cv := (test z hz).convex.self_of_nhds
      exact (test z hz).nonneg _ cv.mem
    · intro z hz
      have a := test z hz
      have mem := a.convex.self_of_nhds.mem
      exact minimum_jet t.radius (t.clock_time y p hp).1 hp hz t.nonnegative t.mixed
        a.convex (t.test_bound y p hp) (a.time _ mem) (a.bounds _ mem)

include t in
theorem covered : g.Covered := g.cover_contacts G t.clockData

end RawClocks

end
end Cusp.FullAtlas.Cuts
#print axioms Cusp.FullAtlas.Cuts.RawClocks.covered
