import ChartData

/-!
# Reconstruction at a regular physical point

Differentiate the labelled graph before solving for its entries. The
longitudinal identity gives the reciprocal spacing and justifies all
divisions. Keeping the label derivative on the right of the identity
also gives the position derivative in an arbitrary direction.
-/
namespace Cusp.FromGraph
open Frame Normal Chain Filter
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]

def physicalJet (e : κ → D) (u : D → E) (z : D) : E × (κ → E) :=
  (u z, fun i => directional e i u z)

def entrySlope (a : κ) (y : ι → κ) (s : Symbols ι E) (p : E × (κ → E)) (i : ι) : ℝ :=
  -(s.ℓ (p.2 (y i)) / s.ℓ (p.2 a))

def recover (a : κ) (y : ι → κ) (s : Symbols ι E) (p : E × (κ → E)) : Q ι E :=
  (p.1, ((s.ℓ (p.2 a))⁻¹, entrySlope a y s p),
    p.2 a - s.ℓ (p.2 a) • s.R (p.1, entrySlope a y s p),
    fun i => p.2 (y i) + entrySlope a y s p i • p.2 a)

def phiRate (a : κ) (l : D →L[ℝ] ℝ) (e : κ → D) (s : Symbols ι E)
    (i : κ) (p : E × (κ → E)) : ℝ :=
  l (e i) + (l (e i) - s.ℓ (p.2 i)) / s.ℓ (p.2 a)

variable {e : κ → D} {t a : κ} {y : ι → κ} {s : Symbols ι E}
  {q r : D → Q ι E} {x : D} {Φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {u : D → E} {A : E → E →L[ℝ] E} {U₀ : E}

/-- Pull back a first derivative without singling out the direction.
The coordinate removed by the chart contributes the term −l(e i). -/
theorem entry_pull {f : D → E} (i : κ)
    (hΦ : DifferentiableAt ℝ Φ x) (hu : DifferentiableAt ℝ u (graphMap e a l Φ x))
    (hf : f =ᶠ[𝓝 x] u ∘ graphMap e a l Φ) :
    directional e i f x = directional e i u (graphMap e a l Φ x) +
      (directional e i Φ x - l (e i)) • directional e a u (graphMap e a l Φ x) := by
  have hd := graphMap_deriv e a l hΦ
  have eq : directional e i f x =
      fderiv ℝ u (graphMap e a l Φ x) (e i + (directional e i Φ x - l (e i)) • e a) :=
    DFunLike.congr_fun ((hu.hasFDerivAt.comp x hd).congr_of_eventuallyEq hf).fderiv (e i)
  rw [eq, map_add, map_smul]
  rfl

namespace ChartData
variable [Fintype ι] (h : ChartData e t a y s q r Φ l u A U₀ x)
include h

theorem entry_label (hΦ : ContDiff ℝ ∞ Φ) (hu : ContDiff ℝ ∞ u) (i : κ) :
    ∀ᶠ z in 𝓝 x, s.ℓ (directional e i u (graphMap e a l Φ z)) +
      (directional e i Φ z - l (e i)) * s.ℓ (directional e a u (graphMap e a l Φ z)) =
      l (e i) := by
  have hl : (s.ℓ ∘ fun z => u (graphMap e a l Φ z) - U₀) =ᶠ[𝓝 x] l := by
    filter_upwards [h.physical.pull,h.label] with z hp hz
    change s.ℓ (u (graphMap e a l Φ z) - U₀) = _
    exact (congrArg (fun v => s.ℓ (v - U₀)) hp.symm).trans hz
  filter_upwards [hl.eventuallyEq_nhds] with z hz
  have hd := graphMap_deriv e a l ((contDiff_infty_iff_fderiv.mp hΦ).1 z)
  have du := (contDiff_infty_iff_fderiv.mp hu).1 (graphMap e a l Φ z)
  have dx := (du.hasFDerivAt.comp z hd).sub_const U₀
  have eq := ((s.ℓ.hasFDerivAt.comp z dx).congr_of_eventuallyEq hz.symm).unique l.hasFDerivAt
  have hi : s.ℓ (fderiv ℝ u (graphMap e a l Φ z)
      (e i + (directional e i Φ z - l (e i)) • e a)) = l (e i) :=
    DFunLike.congr_fun eq (e i)
  rw [map_add, map_smul, map_add, map_smul, smul_eq_mul] at hi
  exact hi

theorem entry_reciprocal (hΦ : ContDiff ℝ ∞ Φ) (hu : ContDiff ℝ ∞ u) :
    ∀ᶠ z in 𝓝 x, (q z).2.1.1 * s.ℓ (directional e a u (graphMap e a l Φ z)) = 1 := by
  filter_upwards [h.entry_label hΦ hu a,h.phi_a] with z hz hj
  change directional e a Φ z = (q z).2.1.1 at hj
  rw [h.physical.label,hj,sub_mul,one_mul,← add_sub_assoc,add_comm,add_sub_cancel_right] at hz
  exact hz

theorem entry_nonzero (hΦ : ContDiff ℝ ∞ Φ) (hu : ContDiff ℝ ∞ u) :
    s.ℓ ((physicalJet e u (graphMap e a l Φ x)).2 a) ≠ 0 := by
  exact right_ne_zero_of_mul_eq_one (h.entry_reciprocal hΦ hu).self_of_nhds

theorem entry_rate (hΦ : ContDiff ℝ ∞ Φ) (hu : ContDiff ℝ ∞ u) (i : κ) :
    directional e i Φ =ᶠ[𝓝 x] phiRate a l e s i ∘ physicalJet e u ∘ graphMap e a l Φ := by
  filter_upwards [h.entry_label hΦ hu i,h.entry_reciprocal hΦ hu] with z hz hj
  simp only [Function.comp_apply,phiRate,physicalJet]
  rw [← sub_eq_iff_eq_add',eq_div_iff (right_ne_zero_of_mul_eq_one hj)]
  exact eq_sub_iff_add_eq'.mpr hz

theorem entry_recover (hΦ : ContDiff ℝ ∞ Φ) (hu : ContDiff ℝ ∞ u) :
    q =ᶠ[𝓝 x] recover a y s ∘ physicalJet e u ∘ graphMap e a l Φ := by
  have hK : ∀ᶠ z in 𝓝 x, ∀ i, (q z).2.1.2 i =
      entrySlope a y s (physicalJet e u (graphMap e a l Φ z)) i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [h.entry_rate hΦ hu (y i),h.phi_y i] with z hrate hk
    change directional e (y i) Φ z = _ at hk
    rw [← hk,hrate]
    simp only [Function.comp_apply,phiRate,h.physical.transverse,zero_add,zero_sub,neg_div,
      entrySlope]
  have hY : ∀ᶠ z in 𝓝 x, ∀ i, directional e (y i) (fun w => (q w).1) z = (q z).2.2.2 i :=
    eventually_all.mpr h.state_y
  have hφ : ∀ᶠ z in 𝓝 x, ∀ i, directional e (y i) Φ z = (q z).2.1.2 i :=
    eventually_all.mpr h.phi_y
  filter_upwards [h.physical.pull.eventuallyEq_nhds,h.phi_a,h.state_a,hK,
    h.entry_reciprocal hΦ hu,hY,hφ] with z hp hj ha hk hr hy hφy
  let p := physicalJet e u (graphMap e a l Φ z)
  have hval : (q z).1 = p.1 := hp.self_of_nhds
  have hslope : (q z).2.1.2 = entrySlope a y s p := funext hk
  change (q z).2.1.1 * s.ℓ (p.2 a) = 1 at hr
  have hd (i : κ) : directional e i (fun w => (q w).1) z =
      p.2 i + (directional e i Φ z - l (e i)) • p.2 a :=
    entry_pull i ((contDiff_infty_iff_fderiv.mp hΦ).1 z)
      ((contDiff_infty_iff_fderiv.mp hu).1 _) hp
  have hA := hd a
  change directional e a Φ z = (q z).2.1.1 at hj
  change directional e a (fun w => (q w).1) z = longitudinal s (q z) at ha
  rw [ha,longitudinal,hj,h.physical.label,sub_smul,one_smul,
    ← add_sub_assoc,add_comm (p.2 a),add_sub_cancel_right] at hA
  have hV : (q z).2.2.1 = p.2 a - s.ℓ (p.2 a) • s.R (p.1,entrySlope a y s p) := by
    have hm := congrArg (fun w : E => s.ℓ (p.2 a) • w) hA
    dsimp only at hm
    rw [smul_add,smul_smul,smul_smul,mul_comm _ (q z).2.1.1,hr,one_smul,one_smul,
      Symbols.uk,hval,hslope] at hm
    exact eq_sub_iff_add_eq'.mpr hm
  refine Prod.ext hval (Prod.ext (Prod.ext (eq_inv_of_mul_eq_one_left hr) hslope)
    (Prod.ext hV (funext fun i => ?_)))
  have hw := hd (y i)
  rw [hy i,hφy i,h.physical.transverse,sub_zero,hslope] at hw
  exact hw

end ChartData
end
end Cusp.FromGraph
