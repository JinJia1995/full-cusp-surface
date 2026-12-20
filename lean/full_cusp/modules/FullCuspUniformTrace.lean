import FullCuspTaylor

/-!
# The signed physical terminal trace with uniform constants

For each fixed spatial point in the tube we first pass to the limit in
physical time. Strict monotonicity of the terminal position identifies the
limiting label, even at the minimum of the spacing. The Taylor estimates on
the common label strip and the lower cubic distance bound then give the
same coefficient and remainder estimate throughout the surface.
-/
namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian FullLeaves Chain SimpleWave StripNorm TerminalUpgrade
open scoped Topology
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : g.Geometry) {h : g.Covered}
  {y : Y 2} {t D a b : ℝ}


theorem terminal_strict (h : g.Covered) (y : Y 2) :
    StrictMonoOn (pos h 0 (T h y) y) (Icc (-G.r) G.r) := by
  let f := pos h 0 (T h y) y
  let c := (chart h).center y
  have cent : c ∈ Ioo (-G.r) G.r := by
    unfold c; rw [← G.end_label];exact G.interior_label (final_mem h y)
  have reg (a : ℝ) (ha : a ∈ Icc (-G.r) G.r) :
      HasDerivAt f (pos h 1 (T h y) y a) a :=
    axial_p h 0 (by decide) y _ (final_mem h y) a (G.restrict ha)
  have increasing (u v : ℝ) (sub : Icc u v ⊆ Icc (-G.r) G.r)
      (exclude : c ∉ Ioo u v) : StrictMonoOn f (Icc u v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc u v)
      (fun a ha => (reg _ (sub ha)).continuousAt.continuousWithinAt)
    intro a ha
    rw [interior_Icc] at ha
    have ha' := sub (Ioo_subset_Icc_self ha)
    have mem := Ioo_subset_Icc_self (G.restrict ha')
    rw [(reg a ha').deriv]
    exact ((chart h).nonnegative y a mem).lt_of_ne fun hz =>
      exclude (by unfold c; rw [← (chart h).unique y a mem hz.symm];exact ha)
  have l := increasing (-G.r) c (Icc_subset_Icc le_rfl cent.2.le) (by simp)
  have r := increasing c G.r (Icc_subset_Icc cent.1.le le_rfl) (by simp)
  intro a ha b hb ab
  rcases le_or_gt b c with left|left
  · exact l ⟨ha.1,ab.le.trans left⟩ ⟨hb.1,left⟩ ab
  rcases le_or_gt c a with right|right
  · exact r ⟨right,ha.2⟩ ⟨right.trans ab.le,hb.2⟩ ab
  exact (l ⟨ha.1,right.le⟩ (right_mem_Icc.mpr cent.1.le) right).trans
    (r (left_mem_Icc.mpr cent.2.le) ⟨left.le,hb.2⟩ left)

private theorem lip_limit {F : Type} [MetricSpace F] {S : Set ℝ} {u d L : ℝ}
    (hd : 0 < d) {f : ℝ → ℝ → F}
    (estimate : ∀ t ∈ Ioo (u-d) u, ∀ a ∈ S, dist (f u a) (f t a) ≤ L*dist u t) :
    TendstoUniformlyOn f (f u) (𝓝[<] u) S := by
  have toward : Tendsto (fun t : ℝ => t) (𝓝[<] u) (𝓝 u) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have zero : Tendsto (fun t => L*dist u t) (𝓝[<] u) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := u)).dist toward).const_mul L
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self _ hd),zero.eventually (gt_mem_nhds hε)]
    with t ht hp a ha
  exact (estimate t ht a ha).trans_lt hp

theorem left_state (h : g.Covered) (y : Y 2) {a x : ℝ}
    (ha : a ∈ Ioo (-G.r) G.r) (hx : pos h 0 (T h y) y a = x) :
    Tendsto (fun t => field h (event t x y))
      (𝓝[<] (T h y)) (𝓝 (state h 0 (T h y) y a)) := by
  have good : ∀ᶠ t in 𝓝[<] (T h y), t ∈ inside h y :=
    Ioo_mem_nhdsLT (sub_lt_self _ g.depth)
  have u := early h y _ (final_mem h y)
  refine state_trace_at_fixed_position ha.1 ha.2 (G.terminal_strict h y) hx
    (Φ := fun t => pos h 0 t y) (U := fun t => state h 0 t y)
    (V := fun t x => field h (event t x y))
    (lip_limit (L := g.C) g.depth ?_) (lip_limit (L := g.C) g.depth ?_) ?_ ?_ ?_ ?_
  · intro t ht z hz
    rw [G.spacing_formula (final_mem h y) hz,G.spacing_formula (Ioo_subset_Icc_self ht) hz]
    exact g.lipP _ 0 (by decide) y z (Ioo_subset_Icc_self (G.restrict hz)) _ u _
      (early h y _ (Ioo_subset_Icc_self ht))
  · intro t ht z hz
    have mem := Ioo_subset_Icc_self (G.restrict hz)
    have v := early h y _ (Ioo_subset_Icc_self ht)
    rw [state_eq h 0 y _ u z mem,state_eq h 0 y _ v z mem]
    exact g.lipQ _ 0 (by decide) y z mem _ u _ v
  · exact fun z hz => (axial_q h 0 (by decide) y _ (final_mem h y) z
      (G.restrict hz)).continuousAt.continuousWithinAt
  · exact good.mono fun t ht => ((chart h).monotone y t ht).mono (fun _ hz => G.restrict hz)
  · exact good.mono fun t ht z hz => (axial_p h 0 (by decide) y t
      (Ioo_subset_Icc_self ht) z (G.restrict hz)).continuousAt.continuousWithinAt
  · exact good.mono fun t ht z hz => (chart h).actual y t ht z (G.restrict hz)


variable {η : ℝ}

theorem terminal_range (h : g.Covered) (edge : G.Margin η)
    (y : Y 2) (z : ℝ) (hz : |z| < G.radius η) :
    ∃ a ∈ Ioo (-G.r) G.r, pos h 0 (T h y) y a = (chart h).location y + z := by
  let t := T h y
  let c := G.A h y t
  have tc : t ∈ last h y := final_mem h y
  have low (a : ℝ) (ha : a ∈ Icc (-G.r) G.r) (limit : η ≤ g.P (pick h y) 1 t y a) :
      G.radius η ≤ |pos h 0 t y a - G.X h y t| := by
    have est := (G.quadratic_bounds tc ha).2
    rw [G.spacing_formula tc ha,show T h y - t = 0 from sub_self _,mul_zero,add_zero] at est
    have sq : η/G.K ≤ (a-c)^2 := by
      rw [div_le_iff₀ (G.K_pos h)]
      unfold c
      linarith only [limit,est,mul_nonneg (G.K_pos h).le (sq_nonneg (a-G.A h y t))]
    have far : Real.sqrt (η/G.K) ≤ |a-c| := by
      simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt sq
    have dist := (G.position_change tc ha).1
    rw [show T h y - t = 0 from sub_self _,mul_zero,zero_mul,add_zero] at dist
    have hk := G.convex
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) far 3)
      (by positivity : 0 ≤ G.k/2/3)).trans dist
  have l : -G.r ∈ Icc (-G.r) G.r := left_mem_Icc.mpr (neg_le_self G.rad.le)
  have r : G.r ∈ Icc (-G.r) G.r := right_mem_Icc.mpr (neg_le_self G.rad.le)
  have hl := low _ l (edge (pick h y) y).1
  have hr := low _ r (edge (pick h y) y).2
  have ht := G.terminal_strict h y
  have cent := G.closed_label tc
  have cl : pos h 0 t y (-G.r) ≤ G.X h y t := ht.monotoneOn l cent cent.1
  have cr : G.X h y t ≤ pos h 0 t y G.r := ht.monotoneOn cent r cent.2
  rw [abs_of_nonpos (sub_nonpos.mpr cl)] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr cr)] at hr
  have loc : G.X h y t = (chart h).location y := G.end_position h y
  have x : (chart h).location y+z ∈ Ioo (pos h 0 t y (-G.r)) (pos h 0 t y G.r) :=
    ⟨by linarith only [loc,hl,(abs_lt.mp hz).1],by linarith only [loc,hr,(abs_lt.mp hz).2]⟩
  have hf : ContinuousOn (pos h 0 t y) (Icc (-G.r) G.r) :=
    fun a ha => (axial_p h 0 (by decide) y t tc a (G.restrict ha)).continuousAt.continuousWithinAt
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc (neg_le_self G.rad.le) hf (Ioo_subset_Icc_self x)
  exact ⟨a,⟨(ht.lt_iff_lt l ha).mp (x.1.trans_eq eq.symm),
    (ht.lt_iff_lt ha r).mp (eq.trans_lt x.2)⟩,eq⟩

theorem slope_norm (h : g.Covered) (y : Y 2) (a : ℝ) (ha : a ∈ Icc (-G.r) G.r) :
    ‖state h 1 (T h y) y a‖ ≤ g.C := by
  have cont : Continuous (fun t => ‖state h 1 t y a‖) :=
    ((state_continuous h 1 (by decide)).comp
      (continuous_id.prodMk (continuous_const (y := (y,a))))).norm
  apply le_of_tendsto (cont.continuousWithinAt (x := T h y) (s := Iio (T h y)))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self _ g.depth)] with t ht
  exact ((chart h).first y t ht a (G.restrict ha)).2.1


/-- No shrinking by the size of the fourth derivative is needed here.
The global lower cubic bound controls the label error on the whole tube. -/
def traceBound (k D C : ℝ) := (D+(2*D/k)*C) / (k^(2/3:ℝ))

private theorem uniform_scalar {v v₀ R : E} {q z B k C : ℝ}
    (hk : 0 < k) (hB : k ≤ B) (hD : 0 < D) (hC : ‖R‖ ≤ C)
    (far : k*|q|^3 ≤ |z|) (p : |z-B*q^3| ≤ D*|q|^4)
    (u : ‖v-v₀-q • R‖ ≤ D*|q|^2) :
    ‖v-v₀-signedCbrt z • (signedCbrt (1/B) • R)‖ ≤ traceBound k D C * |z|^(2/3:ℝ) := by
  have hb := hk.trans_le hB
  have hc := (norm_nonneg _).trans hC
  have cube : 0 < k^(2/3:ℝ) := Real.rpow_pos_of_pos hk _
  have dist := Real.rpow_le_rpow (by positivity) far (by norm_num : (0:ℝ) ≤ 2/3)
  rw [Real.mul_rpow hk.le (by positivity),← Real.rpow_natCast_mul (abs_nonneg q) (3:ℕ),
    show (↑(3 : ℕ) : ℝ) * (2/3) = 2 by norm_num,Real.rpow_two] at dist
  have diff := (cubic_inverse_error hb p).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*D) hk hB) (sq_nonneg _))
  let a := signedCbrt (z/B)
  have eq : v-v₀-a • R = (v-v₀-q • R) + (q-a) • R := by rw [sub_smul]; abel
  rw [smul_smul,← signedCbrt_mul,mul_one_div]
  calc
    ‖v-v₀-a • R‖ ≤ ‖v-v₀-q • R‖ + ‖(q-a) • R‖ := eq ▸ norm_add_le _ _
    _ ≤ D*|q|^2 + (2*D/k*|q|^2)*C := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add u (mul_le_mul diff hC (norm_nonneg _) (by positivity))
    _ = traceBound k D C*(k^(2/3:ℝ)*|q|^2) := by
      unfold traceBound
      rw [← mul_assoc,div_mul_cancel₀ _ cube.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left dist (by unfold traceBound; positivity)

theorem signed_terminal (h : g.Covered) (edge : G.Margin η) (bound : G.TaylorBound D) (hD : 0 < D)
    (y : Y 2) (z : ℝ) (hz : |z| < G.radius η) :
    let A := (chart h).center y
    let P := (chart h).P 3 (T h y) y A
    let V := (chart h).Q 0 (T h y) y A
    let R := (chart h).Q 1 (T h y) y A
    ∃ v, Tendsto (fun t => field h (event t ((chart h).location y+z) y))
      (𝓝[<] (T h y)) (𝓝 v) ∧
      ‖v-V-signedCbrt z • (signedCbrt (6/P) • R)‖ ≤
        traceBound (G.k/6) D g.C * |z|^(2/3:ℝ) := by
  obtain ⟨a,ha,eq⟩ := G.terminal_range h edge y z hz
  let t := T h y
  let A := G.A h y t
  have ht : t ∈ last h y := final_mem h y
  have hb : A ∈ Icc (-G.r) G.r := G.closed_label ht
  have hc : a ∈ Icc (-G.r) G.r := Ioo_subset_Icc_self ha
  have h₀ : pos h 1 t y A = 0 := (G.spacing_formula ht hb 1).trans (G.terminal_zero h y)
  have addr : pos h 0 t y a-G.X h y t = z := by rw [eq,G.end_position];ring
  have hk : G.k/6 ≤ pos h 3 t y A/6 := by
    rw [G.spacing_formula ht hb]
    exact div_le_div_of_nonneg_right
      (G.bend (pick h y) y _ (early h y t ht) A hb).1 (by norm_num)
  have low := (G.position_change ht hc).1
  rw [addr,show T h y - t = 0 from sub_self _,mul_zero,zero_mul,add_zero,
    show G.k/2/3 = G.k/6 by ring] at low
  have p := G.taylor bound hD ht hc
  dsimp only at p
  rw [addr,h₀,zero_mul,zero_add] at p
  have hk' := G.convex
  have estimate := uniform_scalar (by positivity : 0 < G.k/6) hk hD (G.slope_norm h y A hb)
    low p.1 p.2.2
  rw [one_div_div] at estimate
  dsimp only
  rw [← G.end_label]
  exact ⟨_,G.left_state h y ha eq,estimate⟩



/-- First fix the physical longitudinal displacement z. The uniform
remainder constant and radius are chosen before the transverse position. -/
theorem uniform_trace (h : g.Covered) (hη : 0 < η) (edge : G.Margin η)
    (bound : G.TaylorBound D) (hD : 0 < D) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ y : Y 2, ∀ z : ℝ, |z| < ρ →
      ∃ v, Tendsto (fun t => field h (event t ((chart h).location y+z) y))
        (𝓝[<] (T h y)) (𝓝 v) ∧
        ‖v-(chart h).Q 0 (T h y) y ((chart h).center y) -
          signedCbrt z • (signedCbrt (6/(chart h).P 3 (T h y) y ((chart h).center y)) •
            (chart h).Q 1 (T h y) y ((chart h).center y))‖ ≤ C * |z|^(2/3:ℝ) := by
  have := G.convex
  have := g.bound
  exact ⟨G.radius η,traceBound (G.k/6) D g.C,G.radius_pos h hη,
    by unfold traceBound; positivity,G.signed_terminal h edge bound hD⟩

end
end Cusp.FullAtlas.Cuts.Geometry

#print axioms Cusp.FullAtlas.Cuts.Geometry.uniform_trace

