import MHDFourCusp.FirstPlane

/-!
# The scalar majorant on the horizontal reference

Every denominator below uses the earliest plane time. This enlarged
kernel still has a logarithmic integral. The four original physical
times are retained in the transported spacing estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.RegularCost.Horizontal
open MHD MHD.PlaneEquations PlaneRays PlaneFlow Regional Set Filter Topology Family
open scoped ContDiff

variable {D r ε B h : ℝ} {K : Set State} {U V : PlaneRays.Profile}
  {T : ℝ → ℝ} {A C τ a x : Family → ℝ} {i : Family} {z : PlaneFlow.Point}

theorem late {M : ℝ} (g : Ready ε 1 D r C T U τ a x)
    (e : Estimates (fun _ => τ rightFast) V K 6 3 73 18 horizon ε B) (hb : 0 < B)
    (hw : ∀ i, Weighted ε (A i) i (fun _ => τ rightFast) V (τ i))
    (hh : ε^50/2 ≤ h) (hz : Below (lowered (fun _ => τ rightFast) h) z)
    (ht : 73 ≤ z.1) (hi : |α V i z| ≤ 18) (ha : 0 < A i)
    (hm : 5*A i*scale B ≤ M) :
    size V z ≤ majorant ε M (fun _ => τ rightFast) z.1 := by
  have hp := (half_pos (pow_pos e.pos 50)).trans_le hh
  have h₀ : Below (fun _ => τ rightFast) z :=
    ⟨hz.1,lt_of_lt_of_le hz.2 (sub_le_self _ hp.le)⟩
  have hs := scale_pos hb
  have hm' : 0 ≤ M := le_trans (by positivity) hm
  have hl := label_size hb e.pos e.bg h₀ ((e.late z h₀ ht).strip i hi)
  have hg := reserve g hw hh hz ht hi
  have ht' := mul_le_mul_of_nonneg_right hg (norm_nonneg (fderiv ℝ V z (0,1)))
  change _ * size V z ≤ _ * size V z at ht'
  refine le_trans ?_ (majorant_single e.pos hm' (fun _ => τ rightFast) z.1 i)
  rw [kernel,← div_eq_mul_inv,le_div_iff₀ (add_pos_of_nonneg_of_pos
    (abs_nonneg _) (pow_pos e.pos _))]
  apply le_of_mul_le_mul_left _ e.pos
  linarith only [ht',mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 5*A i),
    mul_le_mul_of_nonneg_right hm e.pos.le]

theorem gradient_flat (hr : 0 < r) :
    ∃ M > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ {V}, Regular (fun _ => τ rightFast) V ε →
      ∀ {h}, ε^50/2 ≤ h → ∀ z, Below (lowered (fun _ => τ rightFast) h) z →
      size V z ≤ majorant ε M (fun _ => τ rightFast) z.1 := by
  obtain ⟨A,ha,hw⟩ := weighted hr
  obtain ⟨K,B,hc⟩ := controlled
  obtain ⟨_,c⟩ := hc.exists
  obtain ⟨E,he,he'⟩ := exterior_cost c.compact c.oblique
  have hs := scale_pos c.cost
  let F := ∑ i, 5*A i*scale B
  let M := max (2*scale B) (max (E*B) F)
  have h₁ : 2*scale B ≤ M := le_max_left _ _
  have h₂ : E*B ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₃ : F ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hm : 0 < M := lt_of_lt_of_le (by positivity) h₁
  have hsmall : ∀ᶠ ε in 𝓝 (0:ℝ), B * ε < 1/2 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simp)
  refine ⟨M,hm,?_⟩
  filter_upwards [hw,hc,eventually_nhdsWithin_of_eventually_nhds hsmall]
    with ε w c small D C T U τ a x g V v h hh z hz
  have e := c.estimate _ _ v (fun _ => (cap g).le)
  have hp := (half_pos (pow_pos e.pos 50)).trans_le hh
  have h₀ : Below (fun _ => τ rightFast) z := ⟨hz.1,lt_of_lt_of_le hz.2 (sub_le_self _ hp.le)⟩
  have hbase := majorant_base e.pos hm.le (fun _ => τ rightFast) z.1
  rcases le_total z.1 73 with ht | ht
  · have hi := (abs_le.mp (e.early_spacing _ h₀ ht .rightFast)).1
    have hl := label_size c.cost e.pos e.bg h₀ (e.early_chart z h₀ ht .rightFast)
    have hj : 1/2 ≤ Bootstrap.J (X V) (α V) .rightFast z := by linarith only [hi,small]
    have hn : 0 ≤ size V z := norm_nonneg _
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hj hn,hl,
      mul_le_mul_of_nonneg_right h₁ e.pos.le]) hbase
  by_cases hex : Bootstrap.Exterior (α V) 18 z
  · have hpow : ε^3 ≤ ε := pow_le_of_le_one e.pos.le e.small (by decide)
    have bound := he' V z (e.bg.physical _ h₀) (e.bg.states _ h₀) (B*ε)
      (mul_pos c.cost c.pos).le (fun j => ((e.late z h₀ ht).exterior hex j 0 (by decide)).trans
        (mul_le_mul_of_nonneg_left hpow c.cost.le))
    exact bound.trans (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right h₂ e.pos.le).trans hbase)
  unfold Bootstrap.Exterior at hex
  push_neg at hex
  obtain ⟨i,hi⟩ := hex
  apply late g e c.cost (transfer g v e.bg (w g)) hh hz ht hi.le (ha i)
  exact le_trans (Finset.single_le_sum (f := fun i => 5*A i*scale B)
    (fun j _ => (mul_pos (mul_pos (by norm_num) (ha j)) hs).le) (Finset.mem_univ i)) h₃

theorem gap_flat (hr : 0 < r) :
    ∃ m > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ {V}, Regular (fun _ => τ rightFast) V ε →
      ∀ {h}, ε^50/2 ≤ h → ∀ z, Below (lowered (fun _ => τ rightFast) h) z →
        Enough V (m * ε^51) z := by
  obtain ⟨A,ha,hw⟩ := weighted hr
  let M := ∑ i, A i
  have hi (i : Family) : A i ≤ M :=
    Finset.single_le_sum (f := A) (fun j _ => (ha j).le) (Finset.mem_univ i)
  have hm := (ha .rightFast).trans_le (hi _)
  refine ⟨1/(5*M),by positivity,?_⟩
  filter_upwards [hw] with ε w D C T U τ a x g V v h hh z hz ht i hii
  have he := g.formation.endpoints.separation.positive
  obtain ⟨_,_,c⟩ := g.control
  have bg := (c.estimate _ _ v (fun _ => (cap g).le)).bg
  have hg := reserve g (transfer g v bg (w g)) hh hz ht hii
  have hl := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (abs_nonneg _) : ε^50 ≤ |τ rightFast-z.1|+ε^50) he.le).trans hg
  have hj := nonneg_of_mul_nonneg_right ((mul_pos he (pow_pos he _)).le.trans hl)
    (by have := ha i; positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 5*M),one_mul]
  calc ε^51 = ε*ε^50 := by ring
       _ ≤ _ := hl
       _ ≤ _ := by rw [mul_comm _ (5*M)]; exact mul_le_mul_of_nonneg_right
                     (mul_le_mul_of_nonneg_left (hi i) (by norm_num)) hj

theorem entrance_flat (g : Ready ε 1 D r C T U τ a x) (he : ε ≤ 1)
    (hs : ε ≤ rightFast.τ/4) (hh : h ∈ Icc (ε^50/2) (ε^50)) :
    EntranceGraph ε h (fun _ => τ rightFast) (fun _ => τ rightFast) x := by
  have hp := (half_pos (pow_pos g.formation.endpoints.separation.positive 50)).trans_le hh.1
  have floor := (entrance g he hs hh).lower (x rightFast)
  unfold lowered at floor
  rw [g.tops.contact rightFast] at floor
  exact ⟨contDiff_const,constant_slope _,fun _ => floor,
    fun _ => (sub_lt_self _ hp).trans (cap g),fun _ => sub_lt_self _ hp,
    fun _ => Eventually.of_forall (fun _ => rfl)⟩

theorem regular_flat (hr : 0 < r) :
    ∃ (B m : ℝ) (n : ℕ), 0 < B ∧ 0 < m ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ {V}, Regular (fun _ => τ rightFast) V ε →
        OnGraph ε B m n (fun _ => τ rightFast) V (fun _ => τ rightFast) x := by
  obtain ⟨B,hb,hg⟩ := gradient_flat hr
  obtain ⟨m,hm,hs⟩ := gap_flat hr
  obtain ⟨n,hn⟩ := gronwall horizon_pos hb
  refine ⟨B,m,n,hb,hm,?_⟩
  have hp : 0 < rightFast.τ/4 := by have := rightFast.τ_pos; positivity
  filter_upwards [hg,hs,hn,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε grad gap power small he D C T U τ a x g V v
  have h₀ := g.formation.endpoints.separation.positive
  have range : ∀ _ : Family, 0 ≤ τ rightFast ∧ τ rightFast ≤ horizon/ε :=
    fun _ => time_range g rightFast
  exact ⟨fun _ hh => entrance_flat g (le_of_lt he) (le_of_lt small) hh,
    fun _ hh => gap g v hh,fun _ hh => grad g v hh,majorant_continuous h₀ _ _,
    majorant_pos h₀ hb _,fun _ _ => subinterval h₀ (le_of_lt he) horizon_pos.le hb range,
    power _ range⟩

theorem flat_reference (N : ℕ) (hr : 0 < r) :
    ∃ (B m L : ℝ) (n : ℕ), 0 < B ∧ 0 < m ∧ 0 < L ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ {V}, Regular (fun _ => τ rightFast) V ε →
        Reference N ε B m L n (fun _ => τ rightFast) V (fun _ => τ rightFast) x := by
  obtain ⟨B,m,n,hb,hm,hg⟩ := regular_flat hr
  obtain ⟨K,hk,ho,_,C,hc,he⟩ := estimates N (p := 3) (A := 18) (τ := 73) (δ := 1/2)
    (by decide) horizon_pos.le (by norm_num) le_rfl (by norm_num [Entry.radius]) (by norm_num)
  obtain ⟨H,hH,hh⟩ := power_recovery N hk ho hc.le hm
  refine ⟨B,m,max C H,n,hb,hm,hc.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hg,he] with ε gr est D C₀ T U τ a x g V v
  have e := est _ _ v (fun _ => (cap g).le)
  refine ⟨gr g v,fun _ => time_range g rightFast,fun z hz => (e.state _ hz).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) e.pos.le),?_⟩
  intro h h' z hz k hk'
  have hp := (half_pos (pow_pos e.pos 50)).trans_le h'
  have hy : Below (fun _ => τ rightFast) z :=
    ⟨hz.1,lt_of_lt_of_le hz.2 (sub_le_self _ hp.le)⟩
  exact (hh _ _ _ e z hy ((gr g v).gap h h' z hz) k hk').trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (pow_pos e.pos _).le))

end MHDFourCusp.RegularCost.Horizontal
end
#print axioms MHDFourCusp.RegularCost.Horizontal.gradient_flat
#print axioms MHDFourCusp.RegularCost.Horizontal.gap_flat
#print axioms MHDFourCusp.RegularCost.Horizontal.flat_reference
