import PlaneOuter
import LevelInverse
import PlaneDatum

/-!
# The outer reference solution in physical coordinates

The inverse on the two rays was constructed one time slice at a time.
At an interior point the implicit equation gives a smooth local label.
Uniqueness on the union of the rays identifies it with the chosen inverse.
Differentiation then gives the physical equation for the initial profile
evaluated at this label.
-/
namespace Cusp.SimpleWave
open Filter Set Plane Chain
open scoped ContDiff Topology
noncomputable section

variable {D E κ J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : ℝ → ℝ} {l r c : ℝ} {θ π : D →L[ℝ] ℝ} {x : D} {f : ℝ → E}

def outerCoord (w : ℝ → ℝ) (l r : ℝ) (θ π : D →L[ℝ] ℝ) (z : D) : ℝ :=
  outerInverse w l r (θ z) (π z)

def outerPhysical (f : ℝ → E) (w : ℝ → ℝ) (l r : ℝ) (θ π : D →L[ℝ] ℝ) : D → E :=
  f ∘ outerCoord w l r θ π

/-- The two variables are the time and longitudinal projections. All
other variables may be retained as parameters in the inverse equation. -/
theorem outer_local [CompleteSpace D] (hw : ContDiff ℝ ∞ w)
    (slices : ∀ᶠ z in 𝓝 x, OuterSlice w l r (θ z) c)
    (hy : π x < X w (θ x) l ∨ X w (θ x) r < π x) :
    ContDiffAt ℝ ∞ (outerCoord w l r θ π) x ∧
    ∀ᶠ z in 𝓝 x, outerCoord w l r θ π z ∈ Iic l ∪ Ici r ∧
      X w (θ z) (outerCoord w l r θ π z) = π z := by
  let q := outerCoord w l r θ π
  have p := slices.self_of_nhds
  have hin : π x ∈ outerImage w l r (θ x) := hy.imp (fun a => a.le) (fun a => a.le)
  have hs : q x ∈ Iic l ∪ Ici r ∧ X w (θ x) (q x) = π x := p.inverse_spec hin
  have hopen : q x < l ∨ r < q x := by
    rcases hy with h | h
    · left
      by_contra hn
      rw [← hs.2] at h
      exact (not_le.mpr h) (p.monotone.monotoneOn (Or.inl (show l ≤ l from le_rfl)) hs.1 (le_of_not_gt hn))
    · right
      by_contra hn
      rw [← hs.2] at h
      exact (not_le.mpr h) (p.monotone.monotoneOn hs.1 (Or.inr (show r ≤ r from le_rfl)) (le_of_not_gt hn))
  let H := fun z : D => X w (θ z)
  have hd : ContDiff ℝ ∞ (Function.uncurry H) :=
    contDiff_snd.add ((θ.contDiff.comp contDiff_fst).mul (hw.comp contDiff_snd))
  have hpos := p.positive.trans_le (p.spacing _ hs.1)
  obtain ⟨g,hg,hg0,hge⟩ := FromGraph.level_section (p := H) (x := x) (Φ₀ := q x) (l := π)
    hd.contDiffAt (plane_slope p.speed _ _) hpos.ne' hs.2
  have hn : ∀ᶠ z in 𝓝 x, g z ∈ Iic l ∪ Ici r := by
    rw [← hg0] at hopen
    rcases hopen with h | h
    · filter_upwards [hg.continuousAt.eventually (Iio_mem_nhds h)] with z hz
      exact Or.inl (le_of_lt hz)
    · filter_upwards [hg.continuousAt.eventually (Ioi_mem_nhds h)] with z hz
      exact Or.inr (le_of_lt hz)
  have he : q =ᶠ[𝓝 x] g := by
    filter_upwards [hn,hge,slices] with z h h' s
    change X w (θ z) (g z) = π z at h'
    change outerInverse w l r (θ z) (π z) = g z
    rw [← h']
    exact s.inverse_left h
  refine ⟨hg.congr_of_eventuallyEq he,?_⟩
  change ∀ᶠ z in 𝓝 x, q z ∈ Iic l ∪ Ici r ∧ X w (θ z) (q z) = π z
  filter_upwards [hn,hge,he] with z h h' hz
  rw [hz]
  exact ⟨h,h'⟩

/-- The derivative of the label is obtained by dividing by the spacing. -/
theorem outer_rate {q : D → ℝ} (hw : Differentiable ℝ w) (hq : DifferentiableAt ℝ q x)
    (he : (fun z => X w (θ z) (q z)) =ᶠ[𝓝 x] π)
    (hp : 0 < 1 + θ x * deriv w (q x)) (e : κ → D) (i : κ) :
    directional e i q x = (π (e i) - w (q x) * θ (e i)) / (1 + θ x * deriv w (q x)) := by
  have h := (hw (q x)).hasDerivAt.comp_hasFDerivAt x hq.hasFDerivAt
  have h' := hq.hasFDerivAt.add (θ.hasFDerivAt.mul h)
  have eq := (h'.congr_of_eventuallyEq he.symm).unique π.hasFDerivAt
  have a := DFunLike.congr_fun eq (e i)
  change directional e i q x + (θ x * (deriv w (q x) * directional e i q x) +
    w (q x) * θ (e i)) = π (e i) at a
  apply (eq_div_iff hp.ne').mpr
  linarith only [a]

variable [CompleteSpace D] [Fintype J] [DecidableEq J] {e : κ → D} {t : κ}
  {σ : J → κ} {C : J → E → E →L[ℝ] E}

/-- All transverse derivatives vanish. In the remaining two directions
the common spacing divisor leaves precisely the plane wave identity. -/
theorem outer_solution (k : J) (pt : π (e t) = 0) (rt : θ (e t) = 1)
    (ps : ∀ j, π (e (σ j)) = if j = k then 1 else 0) (rs : ∀ j, θ (e (σ j)) = 0)
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    (wave : ∀ ξ, C k (f ξ) (deriv f ξ) = w ξ • deriv f ξ)
    (slices : ∀ᶠ z in 𝓝 x, OuterSlice w l r (θ z) c)
    (hy : π x < X w (θ x) l ∨ X w (θ x) r < π x) :
    ContDiffAt ℝ ∞ (outerPhysical f w l r θ π) x ∧
      Reg.Solves e t σ C (outerPhysical f w l r θ π) x := by
  obtain ⟨hsm,hval⟩ := outer_local hw slices hy
  let q := outerCoord w l r θ π
  refine ⟨hf.contDiffAt.comp x hsm,?_⟩
  have he : (fun z => X w (θ z) (q z)) =ᶠ[𝓝 x] π := hval.mono (fun _ h => h.2)
  filter_upwards [Entry.diff_near hsm,hval,slices,eventually_eventually_nhds.mpr he] with z hz h s eq
  have rate := outer_rate (q := q) s.speed hz eq (s.positive.trans_le (s.spacing _ h.1)) e
  have du (i : κ) : directional e i (f ∘ q) z =
      ((π (e i) - w (q z) * θ (e i)) / (1 + θ z * deriv w (q z))) • deriv f (q z) := by
    rw [← rate i]
    have d := ((contDiff_infty_iff_deriv.mp hf).1 (q z)).hasDerivAt.hasFDerivAt
    exact DFunLike.congr_fun (d.comp z hz.hasFDerivAt).fderiv (e i)
  change directional e t (f ∘ q) z +
    ∑ j, C j (f (q z)) (directional e (σ j) (f ∘ q) z) = 0
  rw [Finset.sum_eq_single k]
  · rw [du t,du (σ k),pt,rt,ps,rs,if_pos rfl,mul_one,zero_sub,mul_zero,sub_zero,
      neg_div,map_smul,wave,smul_smul,neg_smul,one_div,inv_mul_eq_div,neg_add_cancel]
  · intro j _ hj
    rw [du,ps,rs,if_neg hj,mul_zero,sub_zero,zero_div,zero_smul,map_zero]
  · exact fun hn => (hn (Finset.mem_univ k)).elim

/-- Restricting the two rays only improves the allowed separation. -/
theorem OuterSlice.restrict {s l' r' : ℝ} (p : OuterSlice w l' r' s c)
    (hl : l ≤ l') (hr : r' ≤ r) : OuterSlice w l r s c := by
  have h := hl.trans_lt (p.ordered.trans_le hr)
  refine ⟨p.speed,h,p.positive,?_,p.expand (Or.inl hl) (Or.inr hr) h.le⟩
  intro y hy
  apply p.spacing
  rcases hy with hy | hy
  · exact Or.inl ((show y ≤ l from hy).trans hl)
  · exact Or.inr (hr.trans hy)

omit [CompleteSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Evaluate the solution on the characteristic emanating from ξ. -/
theorem outer_value {ξ : ℝ} (p : OuterSlice w l r (θ x) c)
    (hξ : ξ ∈ Iic l ∪ Ici r) (he : X w (θ x) ξ = π x) :
    outerPhysical f w l r θ π x = f ξ := by
  change f (outerInverse w l r (θ x) (π x)) = f ξ
  rw [← he,p.inverse_left hξ]

/-- A slightly larger pair of rays gives a smooth extension across
both moving edges. The same extension works throughout a closed time
interval about the first compression. -/
theorem Datum.outer_extension {ι : Type*} [Fintype ι] {b : Normal.Symbols ι E} {x₀ : ℝ}
    (k : J) (p : Datum b (C k) f w x₀)
    (tail : ∃ R : ℝ, ∀ x, R ≤ |x| → deriv w x = 0) (hl : l < x₀) (hr : x₀ < r)
    (pt : π (e t) = 0) (rt : θ (e t) = 1)
    (ps : ∀ j, π (e (σ j)) = if j = k then 1 else 0) (rs : ∀ j, θ (e (σ j)) = 0) :
    ∃ l' r' δ : ℝ, l < l' ∧ l' < x₀ ∧ x₀ < r' ∧ r' < r ∧ 0 < δ ∧ δ < T w x₀ ∧
      ∀ z : D, |θ z - T w x₀| ≤ δ → π z ∈ outerImage w l r (θ z) →
        outerPhysical f w l' r' θ π z = outerPhysical f w l r θ π z ∧
        ContDiffAt ℝ ∞ (outerPhysical f w l' r' θ π) z ∧
        Reg.Solves e t σ C (outerPhysical f w l' r' θ π) z := by
  obtain ⟨l',hll,hl'⟩ := exists_between hl
  obtain ⟨r',hr',hrr⟩ := exists_between hr
  have hz := p.compression.terminal_zero
  rw [p.compression.spacing] at hz
  obtain ⟨c,d,_,hd,hdt,est⟩ := outer_interval
    (p.speed.of_le (by simp)) tail p.compression.time_pos hz p.compression.strict hl' hr'
  have hdt' := (half_lt_self hd).trans_le hdt
  refine ⟨l',r',d/2,hll,hl',hr',hrr,half_pos hd,hdt',?_⟩
  intro z ht hy
  obtain ⟨hu,hv⟩ := abs_le.mp ht
  have near : ∀ᶠ y in 𝓝 z, OuterSlice w l' r' (θ y) c := by
    have h : θ z ∈ Ioo 0 (T w x₀ + d) :=
      ⟨by linarith only [hu,hdt'],by linarith only [hv,hd]⟩
    filter_upwards [θ.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds h)] with y h'
    exact est _ ⟨h'.1.le,h'.2.le⟩
  have s := near.self_of_nhds
  constructor
  · obtain ⟨hξ,he⟩ := (s.restrict hll.le hrr.le).inverse_spec hy
    apply outer_value s _ he
    rcases hξ with h | h
    · exact Or.inl (le_trans h hll.le)
    · exact Or.inr (le_trans hrr.le h)
  · apply outer_solution k pt rt ps rs p.smooth p.speed p.wave near
    rcases hy with h | h
    · exact Or.inl (lt_of_le_of_lt h (s.monotone (Or.inl hll.le)
        (Or.inl (show l' ≤ l' from le_rfl)) hll))
    · exact Or.inr (lt_of_lt_of_le (s.monotone (Or.inr (show r' ≤ r' from le_rfl))
        (Or.inr hrr.le) hrr) h)

end
end Cusp.SimpleWave
