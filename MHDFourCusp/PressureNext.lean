import MHDFourCusp.PressureHierarchy

/-!
# The last transverse derivative in the lower multiplier

The coefficient variation is kept separate. The derivative of the
commuted column is charged directly to a word of length one greater,
including when that word belongs to the corrected top energy.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box partialD)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (lowWords topWords lowPower)
open Top (Tube μ Z A)

def coeffSide (q : Chart) (α : Word) (i : Fin 2) (x : Point) :=
  (Top.c q x).T (field q α x) ((Top.base q).change x (.y i))

def part (q : Chart) (v : Point → State) (x : Point) := q.J x * A q x (v x) (v x)

def correction (q : Chart) (α : Word) (x : Point) :=
  part q (coeffSide q α 0) x + part q (coeffSide q α 1) x

def w (b : Box) (q : Chart) (α : Word) (t : ℝ) :=
  μ b q t ^ (2 * lowPower 3 none α)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ H C t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point}

theorem transverse (h : Smooth q x) (α : Word) (i : Fin 2) :
    partialD (.y i) (Z q α) x = Z q (sideIndex i :: α) x + coeffSide q α i x := by
  have hs := h.frame.smooth (h.regular_column α)
  have he : PressureEnergy.Graph.diff (field q α) x (.y i) = field q (sideIndex i :: α) x := by
    rw [h.diff,field,jet_cons,commute h.packed]
    rfl
  exact (hs.Z_deriv (.y i)).trans (by rw [he,Column.Coeff.dZ_restore]; rfl)

theorem side_cont (h : Smooth q x) (α : Word) (i : Fin 2) :
    ContDiffAt ℝ 0 (coeffSide q α i) x := by
  let j : PressureEnergy.Dir := .y i
  have hc := h.regular_column α
  have hv := PressureEnergy.Graph.FrameC1.partial0 j h.frame.V
  have hm := PressureEnergy.Graph.FrameC1.partial0 j h.frame.M
  have hd (a) := PressureEnergy.Graph.FrameC1.partial0 j (h.frame.C a)
  apply (hm.clm_apply (hc.dv.of_le (by simp))).add
  refine ContDiffAt.sum (s := Finset.univ) (f := fun a z =>
    ((Top.base q).change z j).C a ((Top.c q z).Y (field q α z) a) -
    (field q α z).k a • ((Top.c q z).C a (partialD j (Top.base q).V z))) ?_
  intro a _
  exact ((hd a).clm_apply ((h.frame.Y hc a).of_le (by simp))).sub
    (((hc.k a).of_le (by simp)).smul (((h.frame.C a).of_le (by simp)).clm_apply hv))

theorem part_cont (h : Smooth q x) {v : Point → State} (hv : ContDiffAt ℝ 0 v x) :
    ContinuousAt (part q v) x :=
  h.frame.J.continuousAt.mul ((((h.frame.A.of_le (by simp)).clm_apply hv).clm_apply hv).continuousAt)

theorem two (h : Smooth q x) (v u : State) :
    A q x (v+u) (v+u) ≤ 2 * (A q x v v + A q x u u) := by
  have hp : 0 ≤ A q x (v-u) (v-u) := ConeSpeed.metric_nonneg h.valid.ambient _
  simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply] at hp ⊢
  linarith only [hp]

theorem last (h : Smooth q x) (α : Word) :
    (Top.base q).last (field q α) x ≤
      2 * (part q (Z q (sideIndex 0 :: α)) x + part q (Z q (sideIndex 1 :: α)) x +
        correction q α x) := by
  let y (i : Fin 2) := partialD (.y i) (Z q α) x
  change q.J x * ∑ i, A q x (y i) (y i) ≤ _
  simp only [Fin.sum_univ_two,y,transverse h,correction,part]
  refine (mul_le_mul_of_nonneg_left (add_le_add (two h _ _) (two h _ _))
    h.valid.positive.le).trans_eq ?_
  ring

variable (h : Tube b q cut u r R D c₀)
include h

theorem Z_joint (α : Word) : b.Joint (part q (Z q α)) := by
  refine PressureEnergy.Box.Joint.of_at ?_
  intro t ht z hz
  have hs := h.smooth t ht z hz
  exact part_cont hs ((hs.frame.Z (hs.regular_column α)).of_le (by simp))

theorem correction_joint (α : Word) : b.Joint (correction q α) :=
  PressureEnergy.Box.Joint.of_at fun t ht z hz =>
    let hs := h.smooth t ht z hz
    (part_cont hs (side_cont hs α 0)).add (part_cont hs (side_cont hs α 1))

theorem last_mass (ht : t ∈ Icc b.start b.stop) (α : Word) :
    b.mass ((Top.base q).last (field q α)) t ≤
      2 * (b.mass (part q (Z q (sideIndex 0 :: α))) t +
        b.mass (part q (Z q (sideIndex 1 :: α))) t + b.mass (correction q α) t) := by
  have h₁ := Z_joint h (sideIndex 0 :: α)
  have h₂ := Z_joint h (sideIndex 1 :: α)
  have hc := correction_joint h α
  rw [← h₁.mass_add h₂ ht,← (h₁.add h₂).mass_add hc ht,← b.mass_const_mul]
  exact (((h.column α).strip 0).last).mass_le (((h₁.add h₂).add hc).const_mul _)
    (fun s hs z hz => last (h.smooth s hs z hz) α) ht

theorem weight_step (ht : t ∈ Icc b.start b.stop) (α : Word) (i : Fin 2) :
    w b q α t ≤ μ b q t ^ (-(9:ℝ)/5) * w b q (sideIndex i :: α) t := by
  have hm := h.clock.pos t ht
  have hy : sideIndex i ≠ none := by simp [sideIndex]
  have hz := pow_le_pow_left₀ (Exchange.weight_pos hm (Weights.s₀ 3) none α).le
    (Exchange.weight_step hy hm (h.mu_le_one ht) (Weights.s₀ 3) α) 2
  rw [mul_pow, pow_two (μ b q t ^ _),← Real.rpow_add hm,
    show -(9:ℝ)/10 + -(9:ℝ)/10 = -9/5 by norm_num] at hz
  unfold w
  simp only [two_mul, Real.rpow_add hm]
  simp only [sq] at hz
  exact hz


theorem lower_le (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop)
    (hα : α ∈ lower N) :
    w b q α t * wave b q cut ν α t ≤ energy b q cut ν N t := by
  have hp : 0 ≤ weighted b q (positive N) (first b q) t := positive_sum h ht (first_nonneg h ht)
  have he : weighted b q (lower N) (wave b q cut ν) t ≤ energy b q cut ν N t :=
    (le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right (h.total_nonneg ht N))
  exact (Finset.single_le_sum (f := fun β => w b q β t * wave b q cut ν β t)
    (fun β _ => mul_nonneg (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le
      ((h.column β).nonneg a ht).1) hα).trans he

theorem covered_Z (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop)
    (hα : α ∈ positive N) :
    w b q α t * b.mass (part q (Z q α)) t ≤ 2 * energy b q cut ν N t := by
  have hw : 0 ≤ w b q α t := (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le
  rcases Finset.mem_union.mp hα with hl | ht'
  · let g := graph q cut ν
    have he : b.mass (part q (Z q α)) t ≤ b.mass (g.reference (field q α)) t := by
      refine (Z_joint h α).mass_le (((h.column α).strip ν).reference) ?_ ht
      intro s hs z hz
      have hh := h.smooth s hs z hz
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (hh.frame.nonnegY (field q α))) hh.valid.positive.le
    have hu : b.mass (part q (Z q α)) t ≤ 2 * wave b q cut ν α t := by
      have hc := ((h.column α).energy_bounds a ht).1
      unfold wave
      unfold g at he
      linarith only [hc,he]
    apply (mul_le_mul_of_nonneg_left hu hw).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lower_le h a ht hl) (by norm_num)
  · have he : b.mass (part q (Z q α)) t ≤ Top.energy b q α t := by
      refine (Z_joint h α).mass_le ((h.top_current α).joint .t) ?_ ht
      intro s hs z hz
      rw [Top.density]
      have hh := h.smooth s hs z hz
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ =>
          ConeSpeed.metric_nonneg hh.valid.ambient _))) hh.valid.positive.le
    have hw' : w b q α t = Top.weight b q N α t := by
      unfold w lowPower
      rw [StripNorm.mem_topWords.mp ht']
      rfl
    have hp : 0 ≤ weighted b q (positive N) (first b q) t := positive_sum h ht (first_nonneg h ht)
    have hg : 0 ≤ weighted b q (lower N) (wave b q cut ν) t :=
      positive_sum h ht (fun β => ((h.column β).nonneg a ht).1)
    have hs : Top.weight b q N α t * Top.energy b q α t ≤ Top.total b q N t :=
      Finset.single_le_sum (f := fun β => Top.weight b q N β t * Top.energy b q β t)
        (fun β _ => mul_nonneg (h.weight_nonneg ht N _) (h.energy_nonneg ht _)) ht'
    have hb : Top.total b q N t ≤ energy b q cut ν N t := le_add_of_nonneg_left (add_nonneg hp hg)
    apply (mul_le_mul_of_nonneg_left he hw).trans
    rw [hw']
    exact hs.trans (hb.trans (le_mul_of_one_le_left (nonneg h a N ht).1 (by norm_num)))

theorem next_Z (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop)
    (hα : α ∈ lower N) (i : Fin 2) :
    w b q α t * b.mass (part q (Z q (sideIndex i :: α))) t ≤
      μ b q t ^ (-(9:ℝ)/5) * (2 * energy b q cut ν N t) := by
  have hp : sideIndex i :: α ∈ positive N := by
    simp only [positive,Finset.mem_union,lower,Finset.mem_erase,StripNorm.mem_lowWords,
      StripNorm.mem_topWords,List.length_cons,ne_eq,List.cons_ne_nil,not_false_eq_true,
      true_and] at hα ⊢
    omega
  have hn : 0 ≤ b.mass (part q (Z q (sideIndex i :: α))) t :=
    PressureEnergy.Box.mass_nonneg (fun s hs z hz =>
      let hh := h.smooth s hs z hz
      mul_nonneg hh.valid.positive.le (ConeSpeed.metric_nonneg hh.valid.ambient _)) ht
  apply (mul_le_mul_of_nonneg_right (weight_step h ht α i) hn).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (covered_Z h a ht hp)
    (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le

theorem next (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop)
    (hα : α ∈ lower N) :
    w b q α t * b.mass ((Top.base q).last (field q α)) t ≤
      8 * μ b q t ^ (-(9:ℝ)/5) * energy b q cut ν N t +
        2 * w b q α t * b.mass (correction q α) t := by
  have hw : 0 ≤ w b q α t := (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le
  linarith only [mul_le_mul_of_nonneg_left (last_mass h ht α) hw,
    next_Z h a ht hα 0,next_Z h a ht hα 1]


/-- After paying for the actual next word and both coefficient costs, only
the variation T, the differentiated source and the collar appear here. -/
def remaining (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) : Term := fun α t =>
  let g := graph q cut ν
  b.mass (g.errors (field q α) (source q α)) t +
    b.collar (g.current (field q α)) t +
      2 * μ b q t ^ ((9:ℝ)/10) * b.mass (correction q α) t

def price (L : ℝ) := 12 + 2 * (2 * L^2 + L)

omit h in
private theorem pay {m p e v u x y z : ℝ}
    (hm : 0 < m) (h1 : m ≤ 1) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hl : 0 ≤ L) (hv : p * v ≤ e)
    (hx : x ≤ 4 * m ^ (-(9:ℝ)/10) * v + m ^ ((9:ℝ)/10) * z)
    (hy : y ≤ 2 * (2 * L^2 + L) * m ^ (-(1:ℝ)/2) * v)
    (hz : p * z ≤ 8 * m ^ (-(9:ℝ)/5) * e + 2 * p * u) :
    p * (x + y) ≤ price L * m ^ (-(9:ℝ)/10) * e + p * (2 * m ^ ((9:ℝ)/10) * u) := by
  have hh : m ^ ((9:ℝ)/10) * m ^ (-(9:ℝ)/5) = m ^ (-(9:ℝ)/10) := by
    rw [← Real.rpow_add hm]; norm_num
  have ht := mul_le_mul_of_nonneg_left hz (Real.rpow_pos_of_pos hm ((9:ℝ)/10)).le
  rw [mul_add,mul_assoc (8:ℝ) _ e,mul_left_comm _ (8:ℝ),← mul_assoc _ _ e,hh] at ht
  have ha := Real.rpow_le_rpow_of_exponent_ge hm h1 (show -(9:ℝ)/10 ≤ -(1:ℝ)/2 by norm_num)
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha he)
    (show 0 ≤ 2*(2*L^2+L) by positivity)
  have hc := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 2*(2*L^2+L) * m^(-(1:ℝ)/2) by positivity)
  unfold price
  linarith only [ht,hb,hc,mul_le_mul_of_nonneg_left hv (Real.rpow_pos_of_pos hm (-(9:ℝ)/10)).le,
    mul_le_mul_of_nonneg_left (add_le_add hx hy) hp]

theorem pay_wave (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop)
    (hα : α ∈ lower N) :
    w b q α t * waveSource b q cut ν L α t ≤
      price L * μ b q t ^ (-(9:ℝ)/10) * energy b q cut ν N t +
        w b q α t * remaining b q cut ν α t := by
  have hl : 0 ≤ L := (abs_nonneg _).trans
    ((a.compression t ht _ (left_mem_Icc.mpr b.sides)).side 0)
  have hm := h.clock.pos t ht
  have h₁ := h.mu_le_one ht
  have hw : 0 ≤ w b q α t := (Real.rpow_pos_of_pos hm _).le
  have hs := h.column α
  have hq := hs.strip ν
  have hh := hq.errors (hs.local_balance ν)
  have hz := pay hm h₁ hw (nonneg h a N ht).1 hl (lower_le h a ht hα)
    (hs.cost_bound a ht hm)
    (hs.spacing_bound a ht hm h₁ fun _ hz => h.lower ht hz) (next h a ht hα)
  unfold waveSource remaining PressureEnergy.Graph.upper
  dsimp only
  rw [(hh.add hq.cost).mass_add (hq.compensation L) ht,hh.mass_add hq.cost ht]
  linarith only [hz]

def valueLeft (b : Box) (q : Chart) : Term := fun α t =>
  μ b q t ^ (-(1:ℝ)/2) * (2 * b.mass (Top.valueSq q α) t) +
  (b.mass (fun x => Geometry.product q α x + Geometry.coefficient q α x) t +
    b.collar (Geometry.current q α) t)

theorem pay_value (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop)
    (hα : α ∈ positive N) :
    w b q α t * firstSource b q α t ≤
      μ b q t ^ (-(9:ℝ)/10) * energy b q cut ν N t + w b q α t * valueLeft b q α t := by
  have hm := h.clock.pos t ht
  have hw : 0 ≤ w b q α t := (Real.rpow_pos_of_pos hm _).le
  have hg : 0 ≤ weighted b q (lower N) (wave b q cut ν) t :=
    positive_sum h ht (fun β => ((h.column β).nonneg a ht).1)
  have hb : weighted b q (positive N) (first b q) t ≤ energy b q cut ν N t :=
    (le_add_of_nonneg_right hg).trans (le_add_of_nonneg_right (h.total_nonneg ht N))
  have hs : w b q α t * first b q α t ≤ energy b q cut ν N t :=
    (Finset.single_le_sum (f := fun β => w b q β t * first b q β t)
      (fun β _ => mul_nonneg (Real.rpow_pos_of_pos hm _).le (first_nonneg h ht β)) hα).trans hb
  have hh := Real.rpow_le_rpow_of_exponent_ge hm (h.mu_le_one ht)
    (show -(9:ℝ)/10 ≤ -(1:ℝ)/2 by norm_num)
  have hn : b.mass (Value.density q α) t ≤ first b q α t :=
    le_add_of_nonneg_right (PressureEnergy.Box.mass_nonneg (fun s hs z hz =>
      (h.smooth s hs z hz).geo_nonneg α) ht)
  have hi := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hn hw).trans hs)
    (Real.rpow_pos_of_pos hm (-(1:ℝ)/2)).le
  unfold firstSource valueLeft
  linarith only [hi,mul_le_mul_of_nonneg_right hh (nonneg h a N ht).1]


def expense (N : ℕ) (L : ℝ) :=
  ((positive N).card : ℝ) + ((lower N).card : ℝ) * price L

def remainder (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν c₀ H R : ℝ) (N : ℕ) (t : ℝ) :=
  weighted b q (positive N) (valueLeft b q) t +
    weighted b q (lower N) (remaining b q cut ν) t + Top.forcingCost b q N c₀ H R t

theorem expense_nonneg (a : Bounds b q cut ν δ c L) (N : ℕ) : 0 ≤ expense N L := by
  have hl : 0 ≤ L := (abs_nonneg _).trans
    ((a.compression b.start (left_mem_Icc.mpr h.clock.ordered) _ (left_mem_Icc.mpr b.sides)).side 0)
  unfold expense price
  positivity

theorem reduction (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop)
    (N : ℕ) (H : ℝ) :
    loads b q cut ν L c₀ H R N t ≤
      expense N L * μ b q t ^ (-(9:ℝ)/10) * energy b q cut ν N t +
        remainder b q cut ν c₀ H R N t := by
  have hw := Finset.sum_le_sum (s := lower N)
    fun α ha => pay_wave h a ht ha
  have hv := Finset.sum_le_sum (s := positive N)
    fun α ha => pay_value h a ht ha
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hw hv
  apply (add_le_add (add_le_add hv hw) (le_refl (Top.forcingCost b q N c₀ H R t))).trans_eq
  unfold remainder weighted expense w
  ring

/-- The only needed bounds are for the value derivatives, geometric
and commutator work, collar and pure coefficient variations. -/
theorem consume (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop)
    {K ε : ℝ} (hs : remainder b q cut ν c₀ H R N t ≤
      K * μ b q t ^ (-(9:ℝ)/10) * (energy b q cut ν N t + ε^2)) :
    loads b q cut ν L c₀ H R N t ≤
      (expense N L + K) * μ b q t ^ (-(9:ℝ)/10) * (energy b q cut ν N t + ε^2) := by
  apply (reduction h a ht N H).trans
  have hn := mul_nonneg (mul_nonneg (expense_nonneg h a N)
    (Real.rpow_pos_of_pos (h.clock.pos t ht) (-(9:ℝ)/10)).le) (sq_nonneg ε)
  linarith only [hs,hn]


theorem remainder_cont (ν H : ℝ) (N : ℕ) :
    ContinuousOn (remainder b q cut ν c₀ H R N) (Icc b.start b.stop) := by
  have he (α : Word) : ContinuousOn (valueLeft b q α) (Icc b.start b.stop) := by
    have hj : b.Joint (fun z => Geometry.product q α z + Geometry.coefficient q α z) := by
      refine ContinuousOn.congr (h.geometric α).total ?_
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      exact ((h.smooth s hs z hz).geo_balance α).symm
    exact ((h.clock.cont.rpow_const fun t ht => Or.inl (h.clock.pos t ht).ne').mul
      (continuousOn_const.mul (h.value_moment α).mass_cont)).add
      (hj.mass_cont.add (h.geometric α).collar_cont)
  have hw (α : Word) : ContinuousOn (remaining b q cut ν α) (Icc b.start b.stop) :=
    let hs := (h.column α).strip ν
    (((hs.errors ((h.column α).local_balance ν)).mass_cont).add
      hs.regular.collar_cont).add ((continuousOn_const.mul (h.clock.cont.rpow_const
        fun t ht => Or.inl (h.clock.pos t ht).ne')).mul (correction_joint h α).mass_cont)
  exact ((weighted_cont h he).add (weighted_cont h hw)).add (h.forcing_cont N H)

def rate (N : ℕ) (c₀ L : ℝ) := 2 + Top.multiplier N c₀ + expense N L

theorem rate_pos (a : Bounds b q cut ν δ c L) (N : ℕ) : 0 ≤ rate N c₀ L :=
  add_nonneg (add_nonneg (by norm_num) (h.multiplier_nonneg N)) (expense_nonneg h a N)

theorem reduced (a : Bounds b q cut ν δ c L)
    (g : Top.Controlled q.e u r R D C) (hc : 0 ≤ C)
    (ge : Top.Envelope q.e u r H) (hH : 0 < H) (hN : Top.Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (ht : t ∈ Ico b.start b.stop) :
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + damping b q cut ν c c₀ N t ≤
        rate N c₀ L * μ b q t ^ (-(9:ℝ)/10) * energy b q cut ν N t +
          remainder b q cut ν c₀ H R N t := by
  obtain ⟨d,hd,he⟩ := differential h a g hc ge hH hN hA ht
  have ht' := Ico_subset_Icc_self ht
  have hp : 0 ≤ 2+Top.multiplier N c₀ := add_nonneg (by norm_num) (h.multiplier_nonneg N)
  have hw := Real.rpow_le_rpow_of_exponent_ge (h.clock.pos t ht') (h.mu_le_one ht')
    (show -(9:ℝ)/10 ≤ -(4:ℝ)/5 by norm_num)
  have hf : 0 ≤ weighted b q (positive N) (first b q) t := positive_sum h ht' (first_nonneg h ht')
  have hu : 0 ≤ weighted b q (lower N) (wave b q cut ν) t := positive_sum h ht'
    (fun α => ((h.column α).nonneg a ht').1)
  have hb : Top.total b q N t ≤ energy b q cut ν N t := le_add_of_nonneg_left (add_nonneg hf hu)
  have hz := mul_le_mul (mul_le_mul_of_nonneg_left hw hp) hb (h.total_nonneg ht' N)
      (mul_nonneg hp (Real.rpow_pos_of_pos (h.clock.pos t ht') _).le)
  exact ⟨d,hd,he.trans ((add_le_add hz (reduction h a ht' N H)).trans_eq (by unfold rate; ring))⟩

def factor (b : Box) (q : Chart) (N : ℕ) (c₀ L t : ℝ) :=
  Real.exp (Time.potential ((9:ℝ)/10) (rate N c₀ L) c₀ (μ b q t))

def signedCost (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν L c₀ H R : ℝ) (N : ℕ) :=
  Real.exp (10*rate N c₀ L/c₀) * energy b q cut ν N b.start +
    (∫ t in b.start..b.stop, factor b q N c₀ L t * remainder b q cut ν c₀ H R N t)

omit h in
private theorem weighted_product {E W f A a p v : ℝ}
    (he : 0 ≤ E) (hw : 0 ≤ W) (ha : 1 ≤ a)
    (hp : p ≤ -A) (hd : v + W ≤ A * E + f) :
    p * a * E + a * v ≤ a * f - W := by
  have hh := zero_le_one.trans ha
  linarith only [mul_le_mul_of_nonneg_left hd hh,
    mul_le_mul_of_nonneg_right hp (mul_nonneg hh he),le_mul_of_one_le_left hw ha]

theorem signed (a : Bounds b q cut ν δ c L)
    (g : Top.Controlled q.e u r R D C) (hc : 0 ≤ C)
    (ge : Top.Envelope q.e u r H) (hH : 0 < H) (hN : Top.Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) :
    budget b q cut ν c c₀ N ≤ signedCost b q cut ν L c₀ H R N := by
  let E := energy b q cut ν N
  let W := damping b q cut ν c c₀ N
  let f := remainder b q cut ν c₀ H R N
  let K := rate N c₀ L
  let P := fun t => Time.potential ((9:ℝ)/10) K c₀ (μ b q t)
  let B := Real.exp (10*K/c₀)
  have hk : 0 ≤ K := rate_pos h a N
  have hc₀ := h.rate
  have hs : (9:ℝ)/10 < 1 := by norm_num
  have hB (s) (ht : s ∈ Icc b.start b.stop) : 1 ≤ Real.exp (P s) ∧ Real.exp (P s) ≤ B := by
    have h₁ : K / (c₀ * (1 - (9:ℝ)/10)) = 10*K/c₀ := by field_simp; ring
    have hn : 0 ≤ 10*K/c₀ := by positivity
    unfold P Time.potential B
    rw [h₁]
    exact ⟨Real.one_le_exp (mul_nonneg hn (Real.rpow_nonneg (h.clock.pos s ht).le _)),
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hn
        (Real.rpow_le_one (h.clock.pos s ht).le (h.mu_le_one ht) (sub_nonneg.mpr hs.le)))⟩
  have cp : ContinuousOn P (Icc b.start b.stop) := h.clock.continuousPotential hs K
  have cf : ContinuousOn (fun s => Real.exp (P s) * f s) (Icc b.start b.stop) :=
    cp.rexp.mul (remainder_cont h ν H N)
  have cw : ContinuousOn W (Icc b.start b.stop) := damping_cont h ν c N
  have hle : Real.exp (P b.stop) * E b.stop ≤ Real.exp (P b.start) * E b.start +
      ∫ t in b.start..b.stop, Real.exp (P t) * f t - W t := by
    apply Top.integrate_right b.time (cp.rexp.mul (energy_cont h ν N)) (cf.sub cw)
    intro s ht
    have hi := Ico_subset_Icc_self ht
    obtain ⟨v,hv,hv'⟩ := reduced h a g hc ge hH hN hA ht
    obtain ⟨p,hp,hp'⟩ := h.clock.potentialRate hs hk s ht
    rw [← neg_div] at hp'
    refine ⟨_,hp.exp.mul hv,?_⟩
    have hy := weighted_product (nonneg h a N hi).1 (nonneg h a N hi).2
      (hB s hi).1 hp' hv'
    change Real.exp (P s) * p * E s + Real.exp (P s) * v ≤ _
    rw [mul_comm (Real.exp (P s)) p]
    exact hy
  rw [← uIcc_of_le b.time] at cf cw
  rw [intervalIntegral.integral_sub cf.intervalIntegrable cw.intervalIntegrable] at hle
  have hi := left_mem_Icc.mpr b.time
  have ht := right_mem_Icc.mpr b.time
  have hb : E b.stop ≤ _ := le_mul_of_one_le_left (nonneg h a N ht).1 (hB _ ht).1
  have ha : Real.exp (P b.start) * E b.start ≤ B * E b.start :=
    mul_le_mul_of_nonneg_right (hB _ hi).2 (nonneg h a N hi).1
  change E b.stop + (∫ t in b.start..b.stop, W t) ≤ B * E b.start +
    (∫ t in b.start..b.stop, Real.exp (P t) * f t)
  linarith only [ha,hb,hle]


omit h in
/-- The high and low multipliers act on derivatives of the same pressure
solution. The first conclusion retains the signed spacetime remainder.
The second only needs estimates for this remainder and the initial data.
The exponential factor and the threshold do not use a positive
uniform lower bound for the spacing. -/
theorem pressure_estimate (i : Family) (hu : u ∈ oblique) {d : ℝ} (hd : d ≠ 0) :
    ∃ e : PressureRows.Eigen, e.Magnetosonic i u d ∧ ∃ r > (0:ℝ), ∃ H > (0:ℝ),
      ∀ R D c₀ : ℝ, 0 ≤ D → ∃ n : ℕ, ∀ N ≥ n, ∀ (q : Chart) (b : Box) (cut : ℝ → ℝ),
      q.e = e → Tube b q cut u r R D c₀ → ∀ ν δ c L, Bounds b q cut ν δ c L →
      budget b q cut ν c c₀ N ≤ signedCost b q cut ν L c₀ H R N ∧
      ∀ K B ε : ℝ, 0 ≤ K → energy b q cut ν N b.start ≤ B * ε^2 →
        (∀ t ∈ Ico b.start b.stop, remainder b q cut ν c₀ H R N t ≤
          K * μ b q t ^ (-(9:ℝ)/10) * (energy b q cut ν N t + ε^2)) →
        budget b q cut ν c c₀ N + ε^2 ≤
          Real.exp (10 * (rate N c₀ L + K)/c₀) * (B+1) * ε^2 := by
  obtain ⟨e,he,r₁,h₁,hg⟩ := Top.branches i hu hd
  obtain ⟨r₂,h₂,H,hH,hM⟩ := Top.envelope he hu
  refine ⟨e,he,min r₁ r₂,lt_min h₁ h₂,H,hH,?_⟩
  intro R D c₀ hD
  obtain ⟨C,hC,g⟩ := hg R D hD
  obtain ⟨n,hn⟩ := Top.threshold C c₀
  obtain ⟨m,hm⟩ := exists_nat_gt ((10:ℝ)/9 * (2 + 6/5 * Weights.s₀ 3))
  refine ⟨max n m,?_⟩
  intro N hN q b cut hq ht ν δ c L a
  subst e
  have hn' := hn N ((le_max_left _ _).trans hN)
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast (le_max_right n m).trans hN
  have hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3 := by linarith only [hm,hm']
  have hc : Top.Controlled q.e u (min r₁ r₂) R D C :=
    fun he h hδ => g he h (hδ.trans (min_le_left _ _))
  have he' : Top.Envelope q.e u (min r₁ r₂) H :=
    fun w hw => hM w (hw.trans (min_le_right _ _))
  refine ⟨signed ht a hc hC.le he' hH hn' hA,?_⟩
  intro K B ε hk hi hs
  unfold rate
  rw [add_assoc (2 + Top.multiplier N c₀)]
  exact uniform ht a hc hC.le he' hH hn' hA (add_nonneg (expense_nonneg ht a N) hk) hi
    fun t h => consume ht a (Ico_subset_Icc_self h) (hs t h)

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
