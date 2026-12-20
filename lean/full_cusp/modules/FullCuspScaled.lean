import FullCuspRescale
import FullCuspTaylor

/-!
# The incoming profile at a physical offset

For every bounded interval of offsets the same time collar and
remainder constant apply on all transverse lines. Here the physical
offset is the cube of the square root of the minimum spacing,
multiplied by the offset parameter. The coefficients in the limiting
profile are evaluated on the terminal surface.
-/
namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian Chain Scale
open scoped Topology
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : g.Geometry) {h : g.Covered}
  {y : Y 2} {a t D L η ζ : ℝ}

theorem mass_eq (ht : t ∈ last h y) :
    G.mass h y t = G.reduced (pick h y) y t :=
  G.spacing_formula ht (G.closed_label ht) 1

theorem mass_rate (ht : t ∈ last h y) :
    G.a*(T h y-t) ≤ G.mass h y t ∧ G.mass h y t ≤ G.B*(T h y-t) := by
  rw [G.mass_eq ht]
  exact G.moving_rate ht

theorem mass_pos (ht : t ∈ inside h y) : 0 < G.mass h y t :=
  (mul_pos G.slow (sub_pos.mpr ht.2)).trans_le
    (G.mass_rate (Ioo_subset_Icc_self ht)).1

theorem vector_bound (h : g.Covered) (y : Y 2) : ‖vector h y‖ ≤ g.C := by
  have cont : Continuous (fun t => ‖state h 1 t y ((chart h).center y)‖) :=
    ((state_continuous h 1 (by decide)).comp
      (continuous_id.prodMk (continuous_const (y := (y,(chart h).center y))))).norm
  apply le_of_tendsto ((cont.tendsto (T h y)).mono_left
    (nhdsWithin_le_nhds (s := Iio (T h y))))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (T h y) g.depth)] with u hu
  exact ((chart h).first y u hu _ ((chart h).inside y)).2.1

def drift (D : ℝ) := (D*(g.C/G.k) + g.C) / G.a

theorem drift_pos (hD : 0 < D) : 0 < G.drift D :=
  div_pos (add_pos (mul_pos hD (div_pos g.bound G.convex)) g.bound) G.slow

theorem drift_bound (bound : G.TaylorBound D) (hD : 0 < D) (ht : t ∈ inside h y)
    (small : G.mass h y t ≤ 1) :
    |pos h 3 t y (G.A h y t)/6 - beta h y| ≤ G.drift D * Real.sqrt (G.mass h y t) ∧
    ‖state h 1 t y (G.A h y t) - vector h y‖ ≤ G.drift D * Real.sqrt (G.mass h y t) := by
  have tc := Ioo_subset_Icc_self ht
  have endp := final_mem h y
  have a₀ := G.closed_label endp
  have hc := Ioo_subset_Icc_self (G.restrict a₀)
  have label := G.high_lip bound hD tc (G.closed_label tc) a₀
  have la := G.A_lip tc endp
  have lp := g.lipP (pick h y) 3 (by decide) y _ hc _ (early h y t tc) _ (early h y _ endp)
  have lq := g.lipQ (pick h y) 1 (by decide) y _ hc _ (early h y t tc) _ (early h y _ endp)
  rw [← pos_eq h _ _ _ (early h y t tc) _ hc,← pos_eq h _ _ _ (early h y _ endp) _ hc,
    Real.dist_eq,Real.dist_eq] at lp
  rw [← state_eq h _ _ _ (early h y t tc) _ hc,← state_eq h _ _ _ (early h y _ endp) _ hc,
    dist_eq_norm,Real.dist_eq] at lq
  have big : D*|G.A h y t-G.A h y (T h y)| + g.C*|t-T h y| ≤
      G.drift D * Real.sqrt (G.mass h y t) := by
    have mass := G.mass_pos ht
    have low := (G.mass_rate tc).1
    have c : G.mass h y t ≤ Real.sqrt (G.mass h y t) := by
      nlinarith only [Real.sq_sqrt mass.le,Real.sqrt_nonneg (G.mass h y t),small]
    calc
      _ ≤ D*((g.C/G.k)*|t-T h y|) + g.C*|t-T h y| := by gcongr
      _ = (D*(g.C/G.k)+g.C)*(T h y-t) := by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ht.2)];ring
      _ ≤ _ := by
        unfold drift
        rw [div_mul_eq_mul_div,le_div_iff₀ G.slow,mul_assoc,mul_comm (T h y-t)]
        exact mul_le_mul_of_nonneg_left (low.trans c)
          (add_nonneg (mul_nonneg hD.le (div_nonneg g.bound.le G.convex.le)) g.bound.le)
  rw [beta,vector,← G.end_label]
  constructor
  · have q := (abs_sub_le _ _ _).trans ((add_le_add label.1 lp).trans big)
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 6)).trans q
  · exact (via _ _ _).trans ((add_le_add label.2 lq).trans big)

theorem short_label (ht : t ∈ inside h y) (ha : a ∈ Icc (-G.r) G.r)
    (hz : |ζ| ≤ L) (eq : pos h 0 t y a = G.shifted h y t ζ) :
    |a-G.A h y t| ≤ L * Real.sqrt (G.mass h y t) := by
  have tc := Ioo_subset_Icc_self ht
  have low := FromGraph.branch_lower
    (fun x hx => axial_p h 0 (by decide) y t tc x (G.restrict hx))
    (fun x hx => (G.minimal tc hx).1) ha (G.closed_label tc)
  change G.mass h y t * |a-G.A h y t| ≤ |pos h 0 t y a - G.X h y t| at low
  have mp := G.mass_pos ht
  rw [eq,shifted,add_sub_cancel_left,abs_mul,abs_pow,abs_of_nonneg (Real.sqrt_nonneg _)] at low
  apply le_of_mul_le_mul_left _ mp
  calc
    _ ≤ _ := low
    _ ≤ Real.sqrt (G.mass h y t)^3 * L := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by rw [pow_succ,Real.sq_sqrt mp.le];ring

def collar (η L : ℝ) := min (G.duration η) (min 1 (G.radius η/L)/G.B)

theorem collar_pos (h : g.Covered) (hη : 0 < η) (hL : 0 < L) : 0 < G.collar η L :=
  lt_min (G.duration_pos hη) (div_pos (lt_min one_pos (div_pos (G.radius_pos h hη) hL)) G.fast)

theorem scaled_label (edge : G.Margin η) (hL : 0 < L)
    (ht : t ∈ Ico (T h y-G.collar η L) (T h y)) (hz : |ζ| ≤ L) :
    t ∈ inside h y ∧ G.mass h y t ≤ 1 ∧
      ∃ a ∈ Icc (-G.r) G.r, pos h 0 t y a = G.shifted h y t ζ := by
  have hn : t ∈ Ico (T h y-G.duration η) (T h y) :=
    ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1,ht.2⟩
  have now := G.near hn
  have m := G.mass_pos now
  have dist : T h y-t ≤ min 1 (G.radius η/L) / G.B :=
    (sub_le_comm.mp ht.1).trans (min_le_right _ _)
  have size : G.mass h y t ≤ min 1 (G.radius η/L) :=
    (G.mass_rate (Ioo_subset_Icc_self now)).2.trans
      (by rw [mul_comm]; exact (le_div_iff₀ G.fast).mp dist)
  have small := size.trans (min_le_left _ _)
  refine ⟨now,small,G.tube_inverse edge hn ?_⟩
  rw [shifted,add_sub_cancel_left,abs_mul,abs_pow,abs_of_nonneg (Real.sqrt_nonneg _)]
  have sl : Real.sqrt (G.mass h y t) ≤ 1 := Real.sqrt_le_one.mpr small
  calc
    _ ≤ Real.sqrt (G.mass h y t)^3*L := mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ G.mass h y t*L := by
      rw [pow_succ,Real.sq_sqrt m.le]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right m.le sl) hL.le
    _ ≤ _ := (le_div_iff₀ hL).mp (size.trans (min_le_right _ _))

def scaledError (D L : ℝ) : ℝ :=
  max (max (c₀ D (G.drift D) L) (c₁ D (G.drift D) L G.K))
    (max (c₂ D (G.drift D) L g.C) (c₃ D (G.drift D) L G.K g.C))

theorem scaledError_pos (hD : 0 < D) (hL : 0 < L) : 0 < G.scaledError D L := by
  have p := G.drift_pos hD
  exact lt_of_lt_of_le (by unfold c₀;positivity : 0 < c₀ D (G.drift D) L)
    ((le_max_left _ _).trans (le_max_left _ _))

theorem scaled_point (bound : G.TaylorBound D) (hD : 0 < D) (hL : 0 < L)
    (ht : t ∈ inside h y) (small : G.mass h y t ≤ 1)
    (hz : |ζ| ≤ L) (ha : a ∈ Icc (-G.r) G.r) (eq : pos h 0 t y a = G.shifted h y t ζ) :
    G.ScaledAt h (G.scaledError D L) y t ζ a := by
  let s := Real.sqrt (G.mass h y t)
  let A := G.A h y t
  let z := a-A
  let b := pos h 3 t y A / 6
  let J := pos h 1 t y a
  let r := state h 1 t y A
  let X := G.shifted h y t ζ
  have mp := G.mass_pos ht
  have hs : 0 < s := Real.sqrt_pos.mpr mp
  have sq : s^2 = G.mass h y t := Real.sq_sqrt mp.le
  have hW := G.drift_pos hD
  have tc := Ioo_subset_Icc_self ht
  have ne := G.short_label ht ha hz eq
  have change := G.drift_bound bound hD ht small
  have ex := G.taylor bound hD tc ha
  have rest : |s^3 * ζ - (s^2*z+b*z^3)| ≤ D*|z|^4 := by
    rw [sq,show s^3 * ζ = pos h 0 t y a - G.X h y t by
      rw [eq,shifted,add_sub_cancel_left]]
    exact ex.1
  have reg : |J-(s^2+3*b*z^2)| ≤ D*|z|^3 := by rw [sq]; exact ex.2.1
  have loc := Scale.label hs hD hW hL ne change.1 rest
  have spc := Scale.spacing G hs hD hW hL ne hz change.1 reg loc
  have val : field h (event t X y) = state h 0 t y a := by
    rw [show X = pos h 0 t y a from eq.symm]
    exact (chart h).actual y t ht a (G.restrict ha)
  have actual : J • dx h y t X = state h 1 t y a := by
    rw [show X = pos h 0 t y a from eq.symm]
    exact (chart h).axial y t ht a (G.restrict ha)
  have value : ‖field h (event t X y) - G.centerState h y t - z • r‖ ≤ D*|z|^2 := by
    rw [val]
    exact ex.2.2
  have sol := Scale.solution hs hD hW hL ne value change.2 (vector_bound h y) loc
  have grad : ‖J • dx h y t X - r‖ ≤ D*(L*s) := by
    rw [actual]
    exact (G.high_lip bound hD tc ha (G.closed_label tc)).2.trans
      (mul_le_mul_of_nonneg_left ne hD.le)
  have bd : ‖J • dx h y t X‖ ≤ g.C := by
    rw [actual]
    exact ((chart h).first y t ht a (G.restrict ha)).2.1
  have ax := Scale.axial G hs hD hW hL (sq.trans_le (G.minimal tc ha).1)
    grad change.2 bd spc
  rw [sq] at ax spc
  refine ⟨ha,eq,mp,?_,?_,?_,?_⟩
  · exact loc.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hs.le)
  · exact spc.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) hs.le)
  · exact sol.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hs.le)
  · exact ax.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hs.le)

theorem scaled (h : g.Covered) (η D : ℝ) (edge : G.Margin η) (hη : 0 < η)
    (bound : G.TaylorBound D) (hD : 0 < D) : G.Profile h := by
  intro L hL
  refine ⟨G.collar η L,G.scaledError D L,G.collar_pos h hη hL,
    G.scaledError_pos hD hL,?_⟩
  intro y t ht ζ hz
  obtain ⟨now,small,a,ha,eq⟩ := G.scaled_label edge hL ht hz
  exact ⟨a,G.scaled_point bound hD hL now small hz ha eq⟩

end
end Cusp.FullAtlas.Cuts.Geometry

#print axioms Cusp.FullAtlas.Cuts.Geometry.scaled
