import MHDFourCusp.GeneralGraphEarlier

/-!
# A common field for all graphs below a fixed time cap

At any nonnegative event choose the value of one physical development
that reaches the event. Uniqueness on the backward cone identifies
all such values below the cap. At time zero one genuine short solution
is used on the negative side as well. Thus the field is smooth on an
open neighborhood of every regular point used later.
-/

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile Background)
open PlaneFlow (Below Slope Point)
open scoped ContDiff

variable {b ε L : ℝ} {φ : ℝ → State} {T R : ℝ → ℝ} {U V : Profile} {z : Point}

def covered (b : ℝ) (φ : ℝ → State) (ε : ℝ) (z : Point) :=
  ∃ T U, Patch b φ ε T U ∧ Below T z

open Classical in
def unionField (b : ℝ) (φ : ℝ → State) (ε : ℝ) (V : Profile) (z : Point) : State :=
  if h : covered b φ ε z then h.choose_spec.choose z else V z

theorem union_germ
    (agree : ∀ T U S W, Patch b φ ε T U → Patch b φ ε S W →
      ∀ y, Below T y → Below S y → y.1 < L → U y = W y)
    (h : Patch b φ ε T U) (hz : Below T z) (hl : z.1 < L) (ht : 0 < z.1 ∨ U = V) :
    unionField b φ ε V =ᶠ[𝓝 z] U := by
  have hc := (Regional.slope_continuous h.1).comp (@continuous_snd ℝ ℝ _ _)
  have hcase : ∀ᶠ y : Point in 𝓝 z, 0 ≤ y.1 ∨ U = V := by
    rcases ht with ht|he
    · exact (continuousAt_fst.tendsto.eventually (lt_mem_nhds ht)).mono fun _ hy =>
        Or.inl (le_of_lt hy)
    · exact Eventually.of_forall fun _ => Or.inr he
  filter_upwards [continuousAt_fst.eventually_lt hc.continuousAt hz.2,
    continuousAt_fst.eventually_lt continuousAt_const hl,hcase] with y hy hy' hsign
  unfold unionField
  by_cases hp : 0 ≤ y.1
  · have he : covered b φ ε y := ⟨T,U,h,hp,hy⟩
    rw [dif_pos he]
    exact agree _ _ _ _ he.choose_spec.choose_spec.1 h y he.choose_spec.choose_spec.2 ⟨hp,hy⟩ hy'
  have hn : ¬ covered b φ ε y := by
    rintro ⟨_,_,_,h₁,_⟩
    exact hp h₁
  rw [dif_neg hn,hsign.resolve_left hp]

theorem canonical {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {D : ℝ}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0) (hl : 0 < L) :
    ∃ K : Set State, IsCompact K ∧ K ⊆ zone ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p, ∃ W : Profile, ∀ R,
        Slope R → (∀ x, 0 < R x) → (∀ x, R x ≤ L/ε) →
        (∀ z, Below R z → covered (b p) (φ p) ε z) →
        Patch (b p) (φ p) ε R W ∧ Background R W (b p) K := by
  obtain ⟨r,hr,hk,_,hz,hK⟩ := convex_tube
  let K := Metric.cthickening r (background '' fields)
  have hcap := capped_background hb hc h hf hd hs hk hz hr hK hl.le
  refine ⟨K,hk,hz,?_⟩
  filter_upwards [hcap,graph_start hb h hf hs,self_mem_nhdsWithin] with ε ctrl init he
  have he' : 0 < ε := he
  intro p
  obtain ⟨u,hu,V,seed⟩ := init p
  have bg (T U) (h : Patch (b p) (φ p) ε T U) :=
    ctrl p T U h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have agree (T U S W) (h₁ : Patch (b p) (φ p) ε T U)
      (h₂ : Patch (b p) (φ p) ε S W) (y) (hy : Below T y)
      (hy' : Below S y) (hl : y.1 < L/ε) : U y = W y :=
    (bg T U h₁).1.agree_of_physical h₂.1 h₂.2.2.2.1 ((bg T U h₁).2.2 y hy hl.le) hy'
      (fun x _ => (h₁.2.2.1 x).trans (h₂.2.2.1 x).symm)
  let W := unionField (b p) (φ p) ε V
  have zero (x : ℝ) : W =ᶠ[𝓝 (0,x)] V :=
    union_germ agree seed ⟨le_rfl,hu⟩ (div_pos hl he') (Or.inr rfl)
  refine ⟨W,?_⟩
  intro R slope pos cap' cover
  have local_eq (z : Point) (hz : Below R z) :
      ∃ T U, Patch (b p) (φ p) ε T U ∧ Below T z ∧ W =ᶠ[𝓝 z] U := by
    rcases hz.1.eq_or_lt with ht|ht
    · rw [show z = (0,z.2) from Prod.ext ht.symm rfl]
      exact ⟨_,V,seed,⟨le_rfl,hu⟩,zero _⟩
    obtain ⟨T,U,hU,hy⟩ := cover z hz
    exact ⟨T,U,hU,hy,union_germ agree hU hy (hz.2.trans_le (cap' _)) (Or.inl ht)⟩
  have patch : Patch (b p) (φ p) ε R W := by
    refine ⟨slope,pos,fun x => (zero x).self_of_nhds.trans (seed.2.2.1 x),?_,?_⟩
    · intro z hz
      obtain ⟨_,_,hU,hy,heq⟩ := local_eq z hz
      exact solution_congr (hU.2.2.2.1 z hy) heq
    · intro z hz
      obtain ⟨_,_,hU,hy,heq⟩ := local_eq z hz
      filter_upwards [hU.2.2.2.2 z hy,heq.eventuallyEq_nhds] with y h₁ h₂
      exact h₁.congr_of_eventuallyEq h₂
  have states (z) (hz : Below R z) : W z ∈ K :=
    (bg R W patch).1.states z ((bg R W patch).2.2 z hz (hz.2.le.trans (cap' _)))
  exact ⟨patch,slope,patch.2.2.2.1,patch.2.2.2.2,states,
    fun i z hy => zone_speed i (hz (states z hy))⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.canonical
