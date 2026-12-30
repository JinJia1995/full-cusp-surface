import MHDFourCusp.Commuted

/-!
# A maximum principle on a narrow interval of characteristic labels

The spacings may approach zero. For each crossing family choose the sign
of its speed gap and divide the absolute value of its unknown by
2r + sign * (a-b). At a maximum on a closed time truncation we test
the original equation in the direction (J,gap) using only earlier
points. The lower bound on the derivative of the weight is the gap δ,
independent of J. A width with 4 C r ≤ δ gives the bound 3 max(B,1).
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.LabelBarrier
open Set Filter Topology Commuted

def rect (l t b r : ℝ) := Ico l t ×ˢ Icc (b-r) (b+r)
def edge (l b r : ℝ) (q : Point) := q.1 = l ∨ q.2 = b-r ∨ q.2 = b+r
def weight (b r σ : ℝ) (q : Point) := 2*r + σ*(q.2-b)

variable {ι : Type*} {J : Field} {g F : ι → Field}
  {l t b r C δ B σ : ℝ} {q : Point}

/-- Only F is differentiated. The nonnegative time coefficient need
not be bounded away from zero, or even continuous. -/
structure Hypotheses (J : Field) (g F : ι → Field) (l t b r C δ B : ℝ) : Prop where
  diff : ∀ q ∈ rect l t b r, ∀ j, DifferentiableAt ℝ (F j) q
  nonneg : ∀ q ∈ rect l t b r, 0 ≤ J q
  signed : ∀ j, ∃ σ : ℝ, |σ| = 1 ∧ ∀ q ∈ rect l t b r, δ ≤ σ * g j q
  source : ∀ q ∈ rect l t b r, ∀ Z : ℝ, 0 ≤ Z → (∀ k, |F k q| ≤ Z) → ∀ j,
    |J q * D (1,0) (F j) q + g j q * L (F j) q| ≤ C * (1+Z)
  boundary : ∀ q ∈ rect l t b r, edge l b r q → ∀ j, |F j q| ≤ B

/-- A continuous gap bounded away from zero has the required fixed sign. -/
theorem orientation {G : Field} (hδ : 0 < δ) (hc : ContinuousOn G (rect l t b r))
    (hg : ∀ q ∈ rect l t b r, δ ≤ |G q|) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ q ∈ rect l t b r, δ ≤ σ * G q := by
  by_cases h : ∀ q ∈ rect l t b r, 0 ≤ G q
  · exact ⟨1,abs_one,fun q hq => by simpa [abs_of_nonneg (h q hq)] using hg q hq⟩
  push_neg at h
  obtain ⟨p,hp,hn⟩ := h
  refine ⟨-1,by simp,fun y hy => ?_⟩
  have hn' : G y < 0 := by
    by_contra! he
    have hs : Convex ℝ (rect l t b r) := (convex_Ico _ _).prod (convex_Icc _ _)
    obtain ⟨z,hz,h₀⟩ := hs.isPreconnected.intermediate_value hp hy hc
      (show (0:ℝ) ∈ Icc (G p) (G y) from ⟨hn.le,he⟩)
    exact hδ.not_le (by simpa [h₀] using hg z hz)
  simpa [abs_of_neg hn'] using hg y hy

private theorem weight_bounds (hs : |σ| = 1) (hq : q.2 ∈ Icc (b-r) (b+r)) :
    r ≤ weight b r σ q ∧ weight b r σ q ≤ 3*r := by
  have he : |σ * (q.2-b)| ≤ r := by
    rw [abs_mul,hs,one_mul]
    exact abs_le.mpr ⟨by linarith only [hq.1],by linarith only [hq.2]⟩
  unfold weight
  exact ⟨by linarith only [(abs_le.mp he).1],by linarith only [(abs_le.mp he).2]⟩

private def cut (l s b r : ℝ) := Icc l s ×ˢ Icc (b-r) (b+r)

/-- A one-sided test at an interior label includes contact at the upper
edge of the time truncation. -/
private theorem contact {f : Field} {s J₀ g₀ N : ℝ}
    (hp : q ∈ cut l s b r) (he : ¬edge l b r q)
    (hd : DifferentiableAt ℝ f q) (hJ : 0 ≤ J₀)
    (hb : ∀ p ∈ cut l s b r, |f p| ≤ N * weight b r σ p)
    (hmax : |f q| = N * weight b r σ q) :
    N * (σ * g₀) ≤ |J₀ * D (1,0) f q + g₀ * L f q| := by
  let v : Point := (J₀,g₀)
  let X := fun u : ℝ => q + u • v
  have hx : X 0 = q := by simp [X]
  have dx : HasDerivAt X v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)
  have hy : HasDerivAt (f ∘ X) (J₀ * D (1,0) f q + g₀ * L f q) 0 := by
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dx hx.symm
    have hv : v = J₀ • ((1,0) : Point) + g₀ • ((0,1) : Point) := by ext <;> simp [v]
    rw [hv,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    exact h
  have near : ∀ᶠ u in 𝓝[<] (0:ℝ), X u ∈ cut l s b r := by
    have h₁ := hp.1.1.lt_of_ne (fun e => he (Or.inl e.symm))
    have h₂ := hp.2.1.lt_of_ne (fun e => he (Or.inr (Or.inl e.symm)))
    have h₃ := hp.2.2.lt_of_ne (fun e => he (Or.inr (Or.inr e)))
    have lim : Tendsto X (𝓝[<] 0) (𝓝 q) := by
      rw [← hx]
      exact dx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,((continuous_fst.tendsto _).comp lim).eventually (lt_mem_nhds h₁),
      ((continuous_snd.tendsto _).comp lim).eventually (Ioo_mem_nhds h₂ h₃)] with u hu hl ha
    have hu' : (X u).1 ≤ q.1 := add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (show u < 0 from hu).le hJ)
    exact ⟨⟨(show l < (X u).1 from hl).le,hu'.trans hp.1.2⟩,Ioo_subset_Icc_self ha⟩
  apply ge_of_tendsto (((hasDerivAt_iff_tendsto_slope.mp hy).mono_left
    (nhdsLT_le_nhdsNE _)).abs)
  filter_upwards [near,self_mem_nhdsWithin] with u hu hu'
  change N * (σ * g₀) ≤ |slope (f ∘ X) 0 u|
  rw [slope_def_field,sub_zero,abs_div,abs_of_neg (show u < 0 from hu'),
    le_div_iff₀ (neg_pos.mpr hu'),Function.comp_apply,Function.comp_apply,hx,abs_sub_comm]
  apply le_trans _ (abs_sub_abs_le_abs_sub _ _)
  rw [hmax]
  apply le_trans _ (sub_le_sub_left (hb (X u) hu) _)
  change N * (σ * g₀) * -u ≤ N * (2*r + σ*(q.2-b)) - N * (2*r + σ*(q.2+u*g₀-b))
  exact le_of_eq (by ring)

variable [Fintype ι] [Nonempty ι]

/-- The same constant controls all ratios on a closed truncation, and
one family attains it somewhere on that truncation. -/
private theorem maximum_ratio {σ : ι → ℝ} {s : ℝ} (hr : 0 < r)
    (hs : ∀ j, |σ j| = 1) (hls : l ≤ s)
    (hc : ∀ j, ContinuousOn (F j) (cut l s b r)) :
    ∃ N : ℝ, 0 ≤ N ∧ (∀ p ∈ cut l s b r, ∀ j, |F j p| ≤ N * weight b r (σ j) p) ∧
      ∃ j p, p ∈ cut l s b r ∧ |F j p| = N * weight b r (σ j) p := by
  let Q := cut l s b r
  let f := fun j p => |F j p| / weight b r (σ j) p
  have hw (p) (hp : p ∈ Q) (j) : 0 < weight b r (σ j) p :=
    hr.trans_le (weight_bounds (hs j) hp.2).1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hne : Q.Nonempty := ⟨(l,b),⟨le_rfl,hls⟩,by simpa using hr.le,by simpa using hr.le⟩
  have cont (j) : ContinuousOn (f j) Q :=
    (hc j).abs.div (show Continuous (weight b r (σ j)) by
      unfold weight; fun_prop).continuousOn (fun p hp => (hw p hp j).ne')
  choose p hp hm using fun j => hQ.exists_isMaxOn hne (cont j)
  obtain ⟨i,_,h⟩ := Finset.univ.exists_max_image (fun j => f j (p j)) Finset.univ_nonempty
  refine ⟨f i (p i),div_nonneg (abs_nonneg _) (hw _ (hp i) i).le,?_,i,p i,hp i,?_⟩
  · intro y hy j
    exact (div_le_iff₀ (hw y hy j)).mp ((hm j hy).trans (h j (Finset.mem_univ j)))
  · exact (div_mul_cancel₀ _ (hw _ (hp i) i).ne').symm

/-- A single estimate on the half-open rectangle. The upper edge of
the compact truncation passes through the point being estimated. -/
theorem estimate (h : Hypotheses J g F l t b r C δ B)
    (hr : 0 < r) (hsmall : 3*C*r < δ) (hq : q ∈ rect l t b r) (j : ι) :
    |F j q| ≤ 3 * max B (r*C / (δ-3*C*r)) := by
  choose σ sign gap using h.signed
  let Q := cut l q.1 b r
  have sub : Q ⊆ rect l t b r :=
    fun _ hp => ⟨⟨hp.1.1,hp.1.2.trans_lt hq.1.2⟩,hp.2⟩
  have mem : q ∈ Q := ⟨⟨hq.1.1,le_rfl⟩,hq.2⟩
  have hc (i : ι) : ContinuousOn (F i) Q :=
    fun _ hp => (h.diff _ (sub hp) i).continuousAt.continuousWithinAt
  obtain ⟨N,hN,hw,i,p,hp,hm⟩ := maximum_ratio hr sign hq.1.1 hc
  have all (y) (hy : y ∈ Q) (k) : |F k y| ≤ N*(3*r) :=
    (hw y hy k).trans (mul_le_mul_of_nonneg_left (weight_bounds (sign k) hy.2).2 hN)
  have claim : N*r ≤ max B (r*C / (δ-3*C*r)) := by
    by_cases he : edge l b r p
    · apply le_trans _ (le_max_left _ _)
      have lower := mul_le_mul_of_nonneg_left (weight_bounds (sign i) hp.2).1 hN
      exact lower.trans (hm.ge.trans (h.boundary p (sub hp) he i))
    have a := contact (g₀ := g i p) hp he (h.diff _ (sub hp) i) (h.nonneg _ (sub hp))
      (fun y hy => hw y hy i) hm
    have c : N*δ ≤ C*(1+N*(3*r)) :=
      (mul_le_mul_of_nonneg_left (gap i _ (sub hp)) hN).trans
        (a.trans (h.source p (sub hp) _ (by positivity) (all p hp) i))
    apply le_trans _ (le_max_right _ _)
    rw [le_div_iff₀ (sub_pos.mpr hsmall)]
    linarith only [mul_le_mul_of_nonneg_left c hr.le]
  linarith only [all q mem j,claim]

/-- In the smaller strip the bound is independent even of its width.
There is no smallness condition on the length of the time interval. -/
theorem uniform (h : Hypotheses J g F l t b r C δ B)
    (hr : 0 < r) (hδ : 0 < δ) (hsmall : 4*C*r ≤ δ)
    (hq : q ∈ rect l t b r) (j : ι) : |F j q| ≤ 3 * max B 1 := by
  have hs : 3*C*r < δ := by linarith only [hδ,hsmall]
  have hk : r*C / (δ-3*C*r) ≤ 1 := by
    rw [div_le_iff₀ (sub_pos.mpr hs)]
    linarith only [hsmall]
  exact (estimate h hr hs hq j).trans
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl hk) (by norm_num))

theorem bounded (h : Hypotheses J g F l t b r C δ B)
    (hr : 0 < r) (hδ : 0 < δ) (hsmall : 4*C*r ≤ δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ rect l t b r, ∀ j, |F j p| ≤ M :=
  ⟨3 * max B 1,by positivity,fun _ hp => uniform h hr hδ hsmall hp⟩

end MHDFourCusp.LabelBarrier
end
