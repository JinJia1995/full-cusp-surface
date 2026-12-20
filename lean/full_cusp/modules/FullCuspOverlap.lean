import FullCuspAtlas
import FullCuspFar

/-!
# Comparison on two variable time subgraphs

All spatial faces of a box move inward, including the transverse faces.
The energy density and all fluxes are multiplied by a product of smooth
gates, one for each pair of faces. This allows both fields to be undefined
as solutions outside their common graph, and uses no periodicity.
-/
namespace Cusp.FullAtlas.Overlap

open Set Filter Cartesian Chain Reg Strip SimpleWave MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ}

def domain (H : Y n → ℝ) : Set (Space n) :=
  {p | 0 ≤ time n p ∧ time n p < H (transverse p)}

theorem domain_diff {H : Y n → ℝ} (hH : Continuous H) :
    UniqueDiffOn ℝ (domain H) := by
  have hw : Convex ℝ {p | 0 ≤ time n p} := convex_halfSpace_ge (time n).isLinear _
  have hint : (interior {p | 0 ≤ time n p}).Nonempty := by
    refine ⟨event 1 0 (0 : Y n),mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (time n).continuous.continuousAt.eventually
      (Ici_mem_nhds (by rw [time_event]; exact one_pos))
  exact (uniqueDiffOn_convex hw hint).inter
    (isOpen_lt (time n).continuous (hH.comp continuous_transverse))

theorem domain_nhds {H : Y n → ℝ} (hH : Continuous H)
    {p : Space n} (hp : p ∈ domain H) (ht : 0 < time n p) : domain H ∈ 𝓝 p :=
  inter_mem ((time n).continuous.continuousAt.eventually (Ici_mem_nhds ht))
    ((isOpen_lt (time n).continuous (hH.comp continuous_transverse)).mem_nhds hp.2)

theorem bounded_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Y n → ℝ} (hH : Continuous H) {U : Space n → E}
    (hu : ContDiffOn ℝ 1 U (domain H)) {K : Set (Space n)}
    (hK : IsCompact K) (hs : K ⊆ domain H) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, 0 < time n x → ∀ j : Fin (n+1),
      ‖directional e (some j) U x‖ ≤ L := by
  have cd := hu.continuousOn_fderivWithin (domain_diff hH) le_rfl
  have col (i : Fin (n+1)) :
      ContinuousOn (fun x => fderivWithin ℝ U (domain H) x (e (some i))) K :=
    (cd.mono hs).clm_apply continuousOn_const
  choose l hl using fun j => hK.exists_bound_of_continuousOn (col j)
  obtain ⟨L,hL⟩ := (finite_range l).exists_le
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro x hx ht j
  rw [directional,← fderivWithin_of_mem_nhds (domain_nhds hH (hs hx) ht)]
  exact (hl j x hx).trans ((hL _ (mem_range_self j)).trans (le_max_left _ _))

variable {dir : Fin (n+1) → Index n} {ν G : ℝ} {Y₀ : Space n → ℝ}
  {P : Fin (n+1) → Space n → ℝ} {p : Space n} {l r : Point n}

def π (k : Fin (n+1)) : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj (some k)

def w (l r : Point n) (ν : ℝ) (k : Fin (n+1)) :=
  gate (π k) (time n) 0 (l k) (r k) ν 1

def gateSet (l r : Point n) (ν : ℝ) (S : Finset (Fin (n+1))) :=
  ∏ k ∈ S, w l r ν k

def weight (l r : Point n) (ν : ℝ) := gateSet l r ν Finset.univ

def active (l r : Point n) (ν : ℝ) : Set (Space n) :=
  {p | ∀ j, l j + ν * time n p ≤ π j p ∧ π j p ≤ r j - ν * time n p}

theorem active_closed : IsClosed (active l r ν) := by
  simp only [active,setOf_forall]
  apply isClosed_iInter
  intro i
  exact (isClosed_le (continuous_const.add (continuous_const.mul (time n).continuous))
    (π i).continuous).inter (isClosed_le (π i).continuous
      (continuous_const.sub (continuous_const.mul (time n).continuous)))

theorem weight_cont : Continuous (weight l r ν) := by
  unfold weight gateSet
  simp only [← show (fun p => ∏ k ∈ Finset.univ, w l r ν k p) =
      ∏ k ∈ Finset.univ, w l r ν k from funext (fun p => (Finset.prod_apply p _ _).symm)]
  exact continuous_finset_prod _ (fun i _ => (gate_smooth _ _ _ _ _ _ _).continuous)

theorem zero_of_bad (k : Fin (n+1))
    (h : π k p ≤ l k + ν*time n p ∨ r k - ν*time n p ≤ π k p) :
    weight l r ν p = 0 := by
  simp only [weight,gateSet,Finset.prod_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  unfold w gate
  rw [sub_zero,Nat.cast_one,one_mul,one_mul]
  rcases h with h|h
  · rw [coneStep_zero (sub_nonpos.mpr h),zero_mul]
  · rw [coneStep_zero (sub_nonpos.mpr h),mul_zero]

theorem weight_away (h : p ∉ active l r ν) :
    weight l r ν =ᶠ[𝓝 p] (fun _ => 0) := by
  filter_upwards [active_closed.isOpen_compl.mem_nhds h] with z hz
  change ¬ ∀ j, l j + ν*time n z ≤ π j z ∧ π j z ≤ r j - ν*time n z at hz
  obtain ⟨k,hk⟩ := not_forall.mp hz
  exact zero_of_bad k (by
    rcases not_and_or.mp hk with hl|hr
    · exact Or.inl (not_le.mp hl).le
    · exact Or.inr (not_le.mp hr).le)

theorem weight_pos (h : ∀ i, l i + ν * time n p < π i p ∧ π i p < r i - ν * time n p) :
    0 < weight l r ν p := by
  have step {x : ℝ} (hx : 0 < x) : 0 < coneStep x :=
    div_pos (Localize.flat_zero_pos hx) (coneStep_den _)
  simp only [weight,gateSet,Finset.prod_apply,w,gate,sub_zero,Nat.cast_one,one_mul]
  exact Finset.prod_pos fun i _ => mul_pos
    (step (sub_pos.mpr (h i).1)) (step (sub_pos.mpr (h i).2))

structure Current (dir : Fin (n+1) → Index n) (ν G : ℝ)
    (Y₀ : Space n → ℝ) (P : Fin (n+1) → Space n → ℝ) (x : Space n) : Prop where
  density : ContDiffAt ℝ 1 Y₀ x
  flux : ∀ j, ContDiffAt ℝ 1 (P j) x
  positive : 0 ≤ Y₀ x
  speed : ∀ j, |P j x| ≤ ν * Y₀ x
  balance : directional e none Y₀ x + (∑ j, directional e (dir j) (P j) x) ≤ G * Y₀ x

theorem Current.one_gate
    (h : Current dir ν G Y₀ P p) (normal : ∀ j, spatial n (Pi.single j 1) = e (dir j))
    (l r : Point n) (k : Fin (n+1)) :
    Current dir ν G (w l r ν k * Y₀) (fun j => w l r ν k * P j) p := by
  have hw : ContDiffAt ℝ 1 (w l r ν k) p := (gate_smooth _ _ _ _ _ _ _).contDiffAt
  have nn : 0 ≤ w l r ν k p := gate_nonneg _ _ _ _ _ _ _ _
  refine ⟨hw.mul h.density,fun j => hw.mul (h.flux j),
    mul_nonneg nn h.positive,?_,?_⟩
  · intro j
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg nn,Pi.mul_apply,mul_left_comm ν]
    exact mul_le_mul_of_nonneg_left (h.speed j) nn
  · apply gate_balance (π := π k) (ρ := time n) (N := 1)
      (a := 0) (l := l k) (r := r k) k _ _ _ _ h.density h.flux (h.speed k) h.balance
    · simp [π,e]
    · simp [time,e]
    · intro j; rw [← normal j]; simp [π,Pi.single_apply,eq_comm]
    · intro j; rw [← normal j]; rfl

theorem Current.many (h : Current dir ν G Y₀ P p)
    (normal : ∀ j, spatial n (Pi.single j 1) = e (dir j))
    (l r : Point n) (S : Finset (Fin (n+1))) :
    Current dir ν G (gateSet l r ν S * Y₀) (fun j => gateSet l r ν S * P j) p := by
  unfold gateSet
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,one_mul] using h
  | @insert k S hk ih =>
    simpa only [Finset.prod_insert hk,mul_assoc] using ih.one_gate normal l r k

theorem localized (normal : ∀ j, spatial n (Pi.single j 1) = e (dir j))
    (h : p ∈ active l r ν → Current dir ν G Y₀ P p) :
    Current dir ν G (weight l r ν * Y₀) (fun j => weight l r ν * P j) p := by
  by_cases hp : p ∈ active l r ν
  · exact (h hp).many normal l r Finset.univ
  have h0 (f : Space n → ℝ) : weight l r ν * f =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [weight_away hp] with x hx
    rw [Pi.mul_apply,hx,zero_mul]
  have reg (f : Space n → ℝ) : ContDiffAt ℝ 1 (weight l r ν * f) p :=
    contDiffAt_const.congr_of_eventuallyEq (h0 f)
  have d0 (f : Space n → ℝ) (i : Index n) :
      directional e i (weight l r ν * f) p = 0 := by
    rw [directional,(h0 f).fderiv_eq (𝕜 := ℝ)]
    simp
  refine ⟨reg _,fun j => reg _,(h0 Y₀).eq_of_nhds.ge,?_,?_⟩
  · intro j
    rw [(h0 (P j)).eq_of_nhds,(h0 Y₀).eq_of_nhds,abs_zero,mul_zero]
  · simp only [d0,(h0 Y₀).eq_of_nhds,Finset.sum_const_zero,add_zero,mul_zero,le_refl]


open FullCurrent

theorem π_slice (j : Fin (n+1)) (t : ℝ) (z : Point n) : π j (slice t z) = z j := by
  simp [π,FullCurrent.slice,Axes.origin,e]

theorem to_slice (p : Space n) :
    slice (time n p) (fun j => p (some j)) = p := by
  ext i
  cases i with
  | none => exact time_slice _ _
  | some j => exact π_slice j _ _

def block (l r : Point n) (ν b : ℝ) : Set (Space n) :=
  (time n ⁻¹' Icc 0 b) ∩ active l r ν

theorem compact_block (hν : 0 ≤ ν) (b : ℝ) :
    IsCompact (block l r ν b) := by
  have cp : IsCompact ((Function.uncurry slice) '' (Icc 0 b ×ˢ Icc l r)) :=
    (isCompact_Icc.prod isCompact_Icc).image continuous_slice
  apply cp.of_isClosed_subset ((isClosed_Icc.preimage (time n).continuous).inter active_closed)
  intro p hp
  have hn := mul_nonneg hν hp.1.1
  refine ⟨(time n p,fun i => p (some i)),⟨hp.1,?_,?_⟩,to_slice p⟩
  · intro i
    exact (le_add_of_nonneg_right hn).trans (hp.2 i).1
  · intro i
    exact (hp.2 i).2.trans (sub_le_self _ hn)

theorem face_weight {t : ℝ} (ht : 0 ≤ t) (hν : 0 ≤ ν) (k : Fin (n+1))
    (z w : Icc l r) (pair : StripNorm.cellPair l r k z w) :
    weight l r ν (slice t z) = 0 ∧ weight l r ν (slice t w) = 0 := by
  have he := congrFun (show w.val = z.val + (r k-l k) • (Pi.single k 1 : Point n) from pair) k
  simp at he
  have hn := mul_nonneg hν ht
  constructor
  · apply zero_of_bad k
    left
    rw [π_slice,time_slice]
    linarith only [he,w.property.2 k,hn]
  · apply zero_of_bad k
    right
    rw [π_slice,time_slice]
    linarith only [he,z.property.1 k,hn]

set_option maxHeartbeats 2200000 in
/-- Zero initial difference forces zero density in the final interior.
The source estimate only has to hold on the compact moving block. -/
theorem zero_density {b : ℝ} (hb : 0 < b) (hν : 0 ≤ ν) (hG : 0 ≤ G)
    (wide : ∀ j, l j + ν*b < r j - ν*b)
    (normal : ∀ j, spatial n (Pi.single j 1) = e (dir j))
    (hcur : ∀ x ∈ block l r ν b, 0 < time n x → Current dir ν G Y₀ P x)
    (cont : ContinuousOn Y₀ (block l r ν b))
    (base : ∀ x ∈ block l r ν b, time n x = 0 → Y₀ x = 0)
    (p : Space n) (hp : time n p = b)
    (inside : ∀ i, l i + ν*b < π i p ∧ π i p < r i - ν*b) : Y₀ p = 0 := by
  have hn := mul_nonneg hν hb.le
  have widths (i) : l i < r i := by linarith only [wide i,hn]
  let d : Reg.Cone l r e none dir (Axes.origin e none) (spatial n) 0 0 b := {
    cell := ⟨widths,normal,fun τ => by
      simpa only [Axes.origin,one_smul] using (hasDerivAt_id' τ).smul_const (e (n := n) none)⟩
    π := longitudinal n
    ρ := time n
    space := by intro τ z; simp [longitudinal,Axes.origin,e]
    clock := by intro τ z; simp [time,Axes.origin,e]
    pt := by simp [longitudinal,e]
    rt := by simp [time,e]
    ν := ν
    nonneg := hν
    times := hb.le
    wide := by simpa only [sub_zero] using wide 0 }
  let f := weight l r ν * Y₀
  let q := fun j => weight l r ν * P j
  have prop (t) (ht : t ∈ Ioc 0 b) (z : Point n) : Current dir ν G f q (slice t z) := by
    apply localized normal
    intro ha
    exact hcur _ ⟨by rw [mem_preimage,time_slice]; exact Ioc_subset_Icc_self ht,ha⟩
      (by rw [time_slice]; exact ht.1)
  have cf : ContinuousOn f (time n ⁻¹' Icc 0 b) := by
    intro x hx
    by_cases ha : x ∈ active l r ν
    · by_cases hg : x ∈ interior (active l r ν)
      · exact (weight_cont.continuousWithinAt.mul
          ((cont x ⟨hx,ha⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hg)))))
      · have van : weight l r ν x = 0 := by
          by_contra hne
          have hi : ∀ j, l j + ν*time n x < π j x ∧ π j x < r j - ν*time n x := by
            intro j
            exact ⟨lt_of_not_ge fun h => hne (zero_of_bad j (Or.inl h)),
              lt_of_not_ge fun h => hne (zero_of_bad j (Or.inr h))⟩
          have ho : IsOpen {x : Space n | ∀ j, l j + ν*time n x < π j x ∧
              π j x < r j - ν*time n x} := by
            simp only [setOf_forall]
            exact isOpen_iInter_of_finite fun j =>
              (isOpen_lt (continuous_const.add (continuous_const.mul (time n).continuous))
                (π j).continuous).inter
                (isOpen_lt (π j).continuous
                  (continuous_const.sub (continuous_const.mul (time n).continuous)))
          exact hg (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho.mem_nhds hi)
            (fun _ hv j => ⟨(hv j).1.le,(hv j).2.le⟩)))
        have hg₀ : f x = 0 := by simp only [f,Pi.mul_apply,van,zero_mul]
        rw [ContinuousWithinAt,hg₀]
        apply tendsto_nhds.mpr
        intro s ho hmem
        have hs := ho.mem_nhds hmem
        have hc := ((weight_cont (l := l) (r := r) (ν := ν)).continuousWithinAt.mul (cont x ⟨hx,ha⟩)).tendsto
        rw [van,zero_mul] at hc
        change ∀ᶠ y in 𝓝[time n ⁻¹' Icc 0 b] x, f y ∈ s
        rw [eventually_nhdsWithin_iff]
        have hv := eventually_nhdsWithin_iff.mp (hc.eventually hs)
        filter_upwards [hv] with y hy ht
        by_cases hy' : y ∈ active l r ν
        · exact hy ⟨ht,hy'⟩
        · have hz := (weight_away hy').eq_of_nhds
          simp only [f,Pi.mul_apply,hz,zero_mul]
          exact mem_of_mem_nhds hs
    · have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [weight_away ha] with z hz
        simp [f,hz]
      exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt
  let Z := Reg.liftCell l r (Axes.origin e none) (spatial n)
  have hf : ContinuousOn (fun p : ℝ × Icc l r => f (Z p.1 p.2))
      (Icc 0 b ×ˢ univ) := by
    apply cf.comp d.cell.chart.continuousOn
    intro x hx
    change time n (slice x.1 x.2.val) ∈ Icc 0 b
    rw [time_slice]
    exact hx.1
  have faces (t) (ht : t ∈ Ioc 0 b) (j) (_ : j ≠ 0) (z v : Icc l r)
      (pair : StripNorm.cellPair l r j z v) : q j (Z t z) = q j (Z t v) := by
    obtain ⟨hz,hv⟩ := face_weight ht.1.le hν j z v pair
    change weight l r ν (slice t z) * _ = weight l r ν (slice t v) * _
    rw [hz,hv,zero_mul,zero_mul]
  have last : b ∈ Ioc (0 : ℝ) b := ⟨hb,le_rfl⟩
  have estimate := d.continuous_growth (Y := f) (P := q) last hG
    (fun t ht z _ => ⟨(prop t ht z).density,(prop t ht z).flux,(prop t ht z).speed 0,
      (prop t ht z).balance⟩)
    (fun t ht z _ => (prop t ht z).positive) faces hf 1
  have vanish (z : Icc l r) : (d.cut 1 * f) (Z 0 z) = 0 := by
    have ht : time n (Z 0 z) = 0 := time_slice _ _
    by_cases ha : Z 0 z ∈ active l r ν
    · have he := base _ ⟨by rw [mem_preimage,ht]; exact left_mem_Icc.mpr hb.le,ha⟩ ht
      simp [f,he]
    · simp [f,(weight_away ha).eq_of_nhds]
  have estimate' : (∫ z, (d.cut 1 * f) (Z b z) ∂Cell.cellVolume l r) ≤ 0 := by
    refine estimate.trans_eq ?_
    change Real.exp _ * (∫ z, (d.cut 1 * f) (Z 0 z) ∂Cell.cellVolume l r) = 0
    simp only [vanish,integral_zero,mul_zero]
  let z : Point n := fun j => p (some j)
  have hz : z ∈ Icc l r :=
    ⟨fun j => (le_add_of_nonneg_right hn).trans (inside j).1.le,
     fun j => (inside j).2.le.trans (sub_le_self _ hn)⟩
  have hleft : d.left b 0 < z 0 := by
    change l 0 + ν*(b-0) < π 0 p
    rw [sub_zero]
    exact (inside 0).1
  have hright : z 0 < d.right b 0 := by
    change π 0 p < r 0 - ν*(b-0)
    rw [sub_zero]
    exact (inside 0).2
  have atz : f (slice b z) = 0 := cut_zero_interior d
    (fun z _ => (prop b last z).density.continuousAt)
    (fun z _ => (prop b last z).positive) estimate' z hz hleft hright
  have eq : slice b z = p := hp ▸ to_slice p
  rw [eq] at atz
  exact (mul_eq_zero.mp atz).resolve_left (weight_pos (by rwa [hp])).ne'


/-- A box centered below a Lipschitz top can be widened slightly
and still remain below that top at every earlier time. -/
theorem block_below {H : Y n → ℝ} {L δ : ℝ}
    (hν : 0 < ν) (hL : 0 ≤ L) (small : L * ν < 1)
    (slope : ∀ y z, H y - H z ≤ L * dist y z)
    (hδ : 0 < δ) (margin : L * δ < H (transverse p) - time n p) :
    block (fun k => π k p - (ν*time n p + δ))
        (fun k => π k p + (ν*time n p + δ)) ν (time n p) ⊆ domain H := by
  intro x hx
  have tx : time n x ∈ Icc 0 (time n p) := hx.1
  have hp := sub_nonneg.mpr tx.2
  have hd : dist (transverse p) (transverse x) ≤ ν*(time n p - time n x) + δ := by
    apply (dist_pi_le_iff (by positivity : 0 ≤ ν*(time n p-time n x)+δ)).mpr
    intro i
    rw [Real.dist_eq,abs_le]
    have hk := hx.2 i.succ
    change π i.succ p - (ν*time n p + δ) + ν*time n x ≤ π i.succ x ∧
      π i.succ x ≤ π i.succ p + (ν*time n p + δ) - ν*time n x at hk
    change -(ν*(time n p-time n x)+δ) ≤ π i.succ p-π i.succ x ∧
      π i.succ p-π i.succ x ≤ ν*(time n p-time n x)+δ
    constructor <;> linarith only [hk.1,hk.2]
  have hc := (slope _ _).trans (mul_le_mul_of_nonneg_left hd hL)
  exact ⟨tx.1,by linarith only [hc,margin,mul_le_mul_of_nonneg_right small.le hp]⟩

theorem common_block {H J : Y n → ℝ} {L : ℝ}
    (hν : 0 < ν) (hL : 0 ≤ L) (small : L * ν < 1)
    (slope : ∀ y z, H y - H z ≤ L * dist y z)
    (slope' : ∀ y z, J y - J z ≤ L * dist y z)
    (hp : p ∈ domain H ∩ domain J) :
    ∃ (l r : Point n), (∀ i, l i + ν*time n p < π i p ∧ π i p < r i - ν*time n p) ∧
      block l r ν (time n p) ⊆ domain H ∩ domain J := by
  have hd : 0 < L+1 := by positivity
  obtain ⟨δ,hδ,h⟩ := exists_between (show 0 <
    min ((H (transverse p)-time n p)/(L+1)) ((J (transverse p)-time n p)/(L+1))
    from lt_min (div_pos (sub_pos.mpr hp.1.2) hd) (div_pos (sub_pos.mpr hp.2.2) hd))
  have left := (lt_div_iff₀ hd).mp (lt_min_iff.mp h).1
  have right := (lt_div_iff₀ hd).mp (lt_min_iff.mp h).2
  refine ⟨(fun k => π k p-(ν*time n p+δ)),(fun k => π k p+(ν*time n p+δ)),?_,
    subset_inter (block_below hν hL small slope hδ (by linarith only [left,hδ]))
      (block_below hν hL small slope' hδ (by linarith only [right,hδ]))⟩
  intro i
  dsimp
  constructor <;> linarith

section Equation
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
    {B : E → LocalEnergy.Form E} {Ω K : Set E}

/-- Regularity is required only on the incoming subgraph. -/
structure Classical (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (K : Set E) (H : Y n → ℝ) (U : Space n → E) : Prop where
  top : Continuous H
  safe : MapsTo U (domain H) K
  smooth : ContDiffOn ℝ 1 U (domain H)
  pde : ∀ x ∈ domain H, 0 < time n x → equation A D U x

/-- The same slope threshold works for all pairs of subgraphs. -/
def Compares (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (K : Set E) (ν : ℝ) : Prop :=
  ∀ L, 0 ≤ L → L*ν < 1 → ∀ H J : Y n → ℝ,
    (∀ y z, H y - H z ≤ L * dist y z) →
    (∀ y z, J y - J z ≤ L * dist y z) →
    ∀ U V : Space n → E, Classical A D K H U → Classical A D K J V →
      (∀ x, time n x = 0 → U x = V x) → EqOn U V (domain H ∩ domain J)

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 3200000 in
/-- Difference energy on compact moving boxes. No growth bound for
the derivatives in the vicinity of the cusp is used. -/
theorem comparison (sys : Branch.Symmetric A D B Ω) (compact : IsCompact K) (safe : K ⊆ Ω) :
    ∃ ν > 0, Compares A D K ν := by
  obtain ⟨dir,C,F,normal,law,S,hW⟩ :=
    slab_system (R := 1) one_pos (fun _ => 1) (fun _ => one_pos) sys compact safe
  choose speed good flow using S.speed_exists
  obtain ⟨ν,hν⟩ := (finite_range speed).exists_le
  have pos : 0 < ν := (good 0).trans_le (hν _ (mem_range_self _))
  refine ⟨ν,pos,?_⟩
  intro L hL small H J slope slope' U V u v same p hp
  rcases hp.1.1.eq_or_lt with h | h
  · exact same p h.symm
  obtain ⟨l,r,inside,incl⟩ := common_block pos hL small slope slope' hp
  have cp := compact_block (l := l) (r := r) pos.le (time n p)
  obtain ⟨a,ha,bu⟩ := bounded_first u.top u.smooth cp (incl.trans inter_subset_left)
  obtain ⟨b,_,bv⟩ := bounded_first v.top v.smooth cp (incl.trans inter_subset_right)
  obtain ⟨M,hM,estimate⟩ := zeroth_current S (max a b) (ha.trans (le_max_left _ _))
  let Z := block l r ν (time n p)
  let Y₀ := fun x => B (U x) (U x - V x) (U x - V x)
  let P := fun j x => F j (U x) (U x - V x) (U x - V x)
  have inU (x) (hx : x ∈ Z) : U x ∈ S.W := by rw [hW]; exact u.safe (incl hx).1
  have inV (x) (hx : x ∈ Z) : V x ∈ S.W := by rw [hW]; exact v.safe (incl hx).2
  have low (x) (hx : x ∈ Z) : S.lower * ‖U x-V x‖^2 ≤ Y₀ x :=
    (S.metric _ (inU _ hx) _).1
  have eqn {W : Space n → E} {x : Space n} (eq : equation A D W x) :
      directional e none W x + ∑ j, C j (W x) (directional e (dir j) W x) = 0 := by
    rw [law (W x) (fun i => directional e i W x),← add_assoc]
    exact eq
  have cur (x) (hx : x ∈ Z) (ht : 0 < time n x) :
      Current dir ν M Y₀ P x := by
    have first := (incl hx).1
    have second := (incl hx).2
    have su := u.smooth.contDiffAt (domain_nhds u.top first ht)
    have sv := v.smooth.contDiffAt (domain_nhds v.top second ht)
    have gu (j) : ‖directional e (dir j) U x‖ ≤ max a b := by
      rw [directional,← normal j,spatial_single]
      exact (bu x hx ht j).trans (le_max_left _ _)
    have gv (j) : ‖directional e (dir j) V x‖ ≤ max a b := by
      rw [directional,← normal j,spatial_single]
      exact (bv x hx ht j).trans (le_max_right _ _)
    obtain ⟨df,dP,ineq⟩ := estimate U V x su sv (inU _ hx) (inV _ hx)
      (eqn (u.pde x first ht)) (eqn (v.pde x second ht)) gu gv
    have hy : 0 ≤ Y₀ x := (mul_nonneg S.pos.le (sq_nonneg _)).trans (low _ hx)
    exact ⟨df,dP,hy,fun j => (flow j _ (inU _ hx) _).trans
      (mul_le_mul_of_nonneg_right (hν _ (mem_range_self j)) hy),ineq⟩
  have continuous : ContinuousOn Y₀ Z := by
    have cu := u.smooth.continuousOn.mono (incl.trans inter_subset_left)
    have cv := v.smooth.continuousOn.mono (incl.trans inter_subset_right)
    have cc : ContinuousOn (B ∘ U) Z :=
      (show ContinuousOn B Ω from fun z hz =>
        (sys.metric z hz).continuousAt.continuousWithinAt).comp cu
          (fun _ hx => safe (u.safe (incl hx).1))
    exact (cc.clm_apply (cu.sub cv)).clm_apply (cu.sub cv)
  have vanish := zero_density h pos.le hM (fun j => (inside j).1.trans (inside j).2)
    normal cur continuous (fun x _ ht => by simp [Y₀,same x ht]) p rfl inside
  have hmem : p ∈ Z := ⟨⟨h.le,le_rfl⟩,fun i => ⟨(inside i).1.le,(inside i).2.le⟩⟩
  by_contra ne
  have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)
  exact not_le_of_gt (mul_pos S.pos (sq_pos_of_ne_zero nz)) ((low p hmem).trans_eq vanish)

end Equation
end
end Cusp.FullAtlas.Overlap

#print axioms Cusp.FullAtlas.Overlap.comparison

