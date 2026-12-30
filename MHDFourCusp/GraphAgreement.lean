import MHDFourCusp.PlaneUniqueness

/-!
# Agreement above a spacelike graph

The two fields are compared only on a compact part of their common
future. At a hypothetical first failure of a strict exponential
bound it suffices to differentiate on a straight line with the
instantaneous characteristic velocity. No extension of a characteristic
to the lower graph is required.
-/

set_option autoImplicit false
namespace MHDFourCusp.PlaneRays
open MHD MHD.PlaneBlock
open MHD.PlaneEquations (SolutionAt)
open Difference PlaneFlow Set Filter Topology
noncomputable section

theorem strict_at_end {F B : ℝ → ℝ} {u v : ℝ}
    (hf : HasDerivAt F u 0) (hb : HasDerivAt B v 0)
    (hd : |u| < v) (he : ∀ᶠ s in 𝓝[<] (0:ℝ), |F s| < B s) :
    |F 0| < B 0 := by
  have step {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d 0)
      (hp : 0 < d) (hg : ∀ᶠ s in 𝓝[<] (0:ℝ), 0 < g s) : 0 < g 0 := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsLT_le_nhdsNE _)
    obtain ⟨s,hs₁,hs₂,hs₃⟩ := (hg.and ((hs.eventually
      (lt_mem_nhds hp)).and self_mem_nhdsWithin)).exists
    change 0 < slope g 0 s at hs₂
    change s < 0 at hs₃
    rw [slope_def_field,sub_zero,div_pos_iff] at hs₂
    rcases hs₂ with ⟨_,hp'⟩|⟨hl,_⟩ <;> linarith
  rw [abs_lt] at hd ⊢
  have hp := step (hb.add hf) (by linarith [hd.1]) (he.mono fun x hx =>
    by linarith [(abs_lt.mp hx).1])
  have hm := step (hb.sub hf) (by linarith [hd.2]) (he.mono fun x hx =>
    sub_pos.mpr (abs_lt.mp hx).2)
  change 0 < B 0 + F 0 at hp
  change 0 < B 0 - F 0 at hm
  constructor <;> linarith

def pastLine (z : Point) (v s : ℝ) : Point := z + s • ((1,v) : Point)

theorem pastLine_derivative (z : Point) (v : ℝ) : HasDerivAt (pastLine z v) (1,v) 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const ((1,v) : Point)).const_add z)

theorem pastLine_before {z : Point} {v : ℝ} (ht : 0 < z.1) (hv : |v| < 2) :
    ∀ᶠ s in 𝓝[<] (0:ℝ), pastLine z v s ∈ Bootstrap.past 0 z ∧ (pastLine z v s).1 < z.1 := by
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht)] with s hs
  have h₁ : (pastLine z v s).1 = z.1 + s := by simp [pastLine]
  have h₂ : (pastLine z v s).2 - z.2 = s*v := by simp [pastLine]
  have ha : 0 ≤ z.1+s := by linarith [hs.1]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [h₁]; exact ⟨ha,by linarith [hs.2]⟩
  · rw [h₂,h₁,abs_mul,abs_of_neg hs.2]
    linarith only [mul_le_mul_of_nonneg_left hv.le (neg_pos.mpr hs.2).le]
  · change 0 ≤ (pastLine z v s).1
    rwa [h₁]
  · rw [h₁]; linarith [hs.2]

variable {U V : Profile} {R : ℝ → ℝ} {b : ℝ} {z : Point}

theorem strict_modes (C δ : ℝ) (hd : 0 < δ)
    (hu : SolutionAt b U z) (hv : SolutionAt b V z)
    (bound : ∀ d : ℝ, (∀ j, |mode j U V z| ≤ d) → ∀ i, |source i U V z| ≤ C * d)
    (earlier : ∀ i, ∀ᶠ s in 𝓝[<] (0:ℝ),
      |mode i U V (pastLine z (speed U i z) s)| < δ * Real.exp ((C+1)*(z.1+s))) :
    ∀ i, |mode i U V z| < δ * Real.exp ((C+1)*z.1) := by
  let B := fun s => δ * Real.exp ((C+1)*(z.1+s))
  have db : HasDerivAt B ((C+1)*B 0) 0 := by
    convert ((((hasDerivAt_id' (0:ℝ)).const_add z.1).const_mul (C+1)).exp.const_mul δ) using 1
    dsimp [B]; ring
  have df (i) : HasDerivAt (mode i U V ∘ pastLine z (speed U i z)) (source i U V z) 0 := by
    rw [← equation hu hv]
    have h := pastLine_derivative z (speed U i z)
    exact (((mode_smooth hu hv i).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
      _ h (by simp [pastLine]))
  have closed (i) : |mode i U V z| ≤ B 0 := by
    have h₁ := ((df i).continuousAt.abs.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0)))
    have h₂ := db.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
    have he := le_of_tendsto_of_tendsto h₁ h₂ ((earlier i).mono fun _ he => he.le)
    simpa [pastLine] using he
  intro i
  have hp : 0 < B 0 := mul_pos hd (Real.exp_pos _)
  have he := strict_at_end (df i) db (by linarith only [bound _ closed i,hp]) (earlier i)
  simpa [B,pastLine] using he

def between (R : ℝ → ℝ) (z : Point) := cone z ∩ {y : Point | R y.2 ≤ y.1}

theorem agree_above (hr : Continuous R) (hp : ∀ x, 0 < R x)
    (hz : R z.2 ≤ z.1)
    (hu : ∀ y ∈ between R z, SolutionAt b U y)
    (hv : ∀ y ∈ between R z, SolutionAt b V y)
    (hs : ∀ y ∈ between R z, ∀ i, |speed U i y| < 2)
    (hi : ∀ x, U (R x,x) = V (R x,x)) : U z = V z := by
  have hc : IsCompact (between R z) :=
    (compact_cone z).inter_right (isClosed_le (hr.comp continuous_snd) continuous_fst)
  obtain ⟨C,hC⟩ := source_bound hc hu hv
  have ht := (hp z.2).le.trans hz
  have htip : z ∈ between R z := ⟨(Bootstrap.tip le_rfl ht).1,hz⟩
  have small (δ : ℝ) (hd : 0 < δ) :
      ∀ i, |mode i U V z| < δ * Real.exp ((C+1)*z.1) := by
    let P := fun y : Point => y.1 < R y.2 ∨
      ∀ i, |mode i U V y| < δ * Real.exp ((C+1)*y.1)
    suffices P z from this.resolve_left hz.not_lt
    apply Bootstrap.cone_induction (r := 0) le_rfl ht P
    · intro y hy good
      by_cases h : y.1 < R y.2
      · exact (continuousAt_fst.eventually_lt
          (hr.comp continuous_snd).continuousAt h).mono fun _ he => Or.inl he
      have mem : y ∈ between R z := ⟨hy.1,le_of_not_gt h⟩
      have hf := good.resolve_left h
      apply Eventually.mono _ fun _ he => Or.inr he
      apply eventually_all.mpr
      intro i
      exact (mode_smooth (hu y mem) (hv y mem) i).continuousAt.abs.eventually_lt
        (continuousAt_const.mul (continuousAt_const.mul continuousAt_fst).rexp) (hf i)
    · intro y hy past
      rcases lt_trichotomy y.1 (R y.2) with h|h|h
      · exact Or.inl h
      · have hxy : U y = V y := by
          have k := hi y.2
          rw [← h] at k
          exact k
        exact Or.inr fun i => by
          rw [mode,hxy,sub_self,map_zero,abs_zero]
          exact mul_pos hd (Real.exp_pos _)
      have mem : y ∈ between R z := ⟨hy.1,h.le⟩
      right
      apply strict_modes C δ hd (hu y mem) (hv y mem) (hC y mem)
      intro i
      have ht' := (hp _).trans h
      have he : Tendsto (pastLine y (speed U i y)) (𝓝[<] 0) (𝓝 y) := by
        simpa [pastLine] using ((pastLine_derivative y (speed U i y)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio 0)))
      have hg : ∀ᶠ p : Point in 𝓝 y, R p.2 < p.1 :=
        (hr.comp continuous_snd).continuousAt.eventually_lt continuousAt_fst h
      filter_upwards [pastLine_before ht' (hs y mem i),he.eventually hg] with s p hhi
      have hw := (past _ p.1 p.2).resolve_left (not_lt.mpr hhi.le)
      simpa [pastLine] using hw i
  have hzero (i) : mode i U V z = 0 := by
    by_contra hn
    have he := Real.exp_pos ((C+1)*z.1)
    have k := small _ (div_pos (abs_pos.mpr hn) he) i
    rw [div_mul_cancel₀ _ he.ne'] at k
    exact (lt_irrefl _) k
  apply sub_eq_zero.mp
  have h₁ := hu z htip
  rw [decompose h₁.admissible h₁.plane.self_of_nhds.2.2.2 (tangent_diff h₁ (hv z htip))]
  exact Finset.sum_eq_zero fun i _ => by
    change mode i U V z • _ = _
    rw [hzero i,zero_smul]

theorem above_offset (h : Slope R) {y : Point} (hy : y ∈ cone z) :
    y.1 - R y.2 ≤ z.1 - R z.2 := by
  have k := hy.2
  rw [abs_sub_comm] at k
  linarith only [h z.2 y.2,k]

end
end MHDFourCusp.PlaneRays
