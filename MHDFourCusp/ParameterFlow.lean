import MHDFourCusp.ParameterGlobal
import MHDFourCusp.PlaneFlow

/-!
# Localizing a jointly smooth velocity

We cut off the velocity in all three variables near the compact strip
swept out by one trajectory. The same cutoff computes the physical
trajectory in a neighborhood of its parameter, time and label. This works
at t = 0 without assigning a physical meaning to negative time.
-/

set_option autoImplicit false
namespace MHDFourCusp.PlaneFlow.Parameter
open Filter Set Topology
open scoped ContDiff
noncomputable section

/-- The finite bump construction of PlaneCutoff on the product with the
parameter line. -/
private structure Cutoff (S K : Set Triple) (χ : ScalarFamily) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  bounds : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1
  outside : ∀ z ∉ S, ∀ᶠ w in 𝓝 z, χ w = 0
  inside : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, χ w = 1

private theorem cutoff {S K : Set Triple} (hs : IsOpen S) (hk : IsCompact K) (sub : K ⊆ S) :
    ∃ χ, Cutoff S K χ := by
  apply hk.induction_on (p := fun k => ∃ χ, Cutoff S k χ)
  · exact ⟨fun _ => 0,contDiff_const,HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp [Function.support]),fun _ => ⟨le_rfl,zero_le_one⟩,
      fun _ _ => Eventually.of_forall (fun _ => rfl),by simp⟩
  · rintro _ _ e ⟨χ,h⟩
    exact ⟨χ,{ h with inside := fun x hx => h.inside x (e hx) }⟩
  · rintro _ _ ⟨χ,hχ⟩ ⟨ψ,hψ⟩
    refine ⟨fun x => χ x + (1-χ x)*ψ x, hχ.smooth.add
      ((contDiff_const.sub hχ.smooth).mul hψ.smooth),
      hχ.compact.add (hψ.compact.mul_left (f := fun x => 1-χ x)),?_,?_,?_⟩
    · intro z
      obtain ⟨a,b⟩ := hχ.bounds z
      obtain ⟨c,d⟩ := hψ.bounds z
      exact ⟨add_nonneg a (mul_nonneg (sub_nonneg.mpr b) c),
        by linarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d)]⟩
    · intro z hz
      filter_upwards [hχ.outside z hz,hψ.outside z hz] with w hw hw'
      simp [hw,hw']
    · rintro z (hz|hz)
      · filter_upwards [hχ.inside z hz] with w hw
        simp [hw]
      · filter_upwards [hψ.inside z hz] with w hw
        simp [hw]
  · intro x hx
    obtain ⟨d,hd,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds (sub hx))
    let φ : ContDiffBump x := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
    refine ⟨Metric.ball x (d/2),mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hd)),φ,φ.contDiff,φ.hasCompactSupport,
      fun _ => ⟨φ.nonneg,φ.le_one⟩,?_,?_⟩
    · intro z hz
      have h : d < dist z x := lt_of_not_ge fun e => hz (hsub e)
      filter_upwards [(continuous_id.dist (continuous_const (y := x))).continuousAt
        (x := z) |>.eventually (lt_mem_nhds h)] with w hw
      exact φ.zero_of_le_dist (le_of_lt hw)
    · intro z hz
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)

def jointSafe (V : ScalarFamily) :=
  interior {z | ContDiffAt ℝ ∞ V z ∧ |V z| < 2}

theorem mem_jointSafe {V : ScalarFamily} {z : Triple}
    (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ V w) (b : |V z| < 2) : z ∈ jointSafe V :=
  mem_interior_iff_mem_nhds.mpr (h.and (h.self_of_nhds.continuousAt.abs.eventually
    (gt_mem_nhds b)))

theorem cut_velocity {V : ScalarFamily} {K : Set Triple} (hk : IsCompact K) (sub : K ⊆ jointSafe V) :
    ∃ F, Global F ∧ ∀ z ∈ K, F =ᶠ[𝓝 z] V := by
  obtain ⟨χ,hχ⟩ := cutoff isOpen_interior hk sub
  refine ⟨fun w => χ w * V w, ⟨?_, hχ.compact.mul_right, ?_⟩, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ jointSafe V
    · have h : ContDiffAt ℝ ∞ V z ∧ |V z| < 2 := by
        exact (show ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ V w ∧ |V w| < 2 from
          mem_interior_iff_mem_nhds.mp hz).self_of_nhds
      exact hχ.smooth.contDiffAt.mul h.1
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hχ.outside z hz] with w hw
      simp [hw]
  · intro z
    by_cases hz : z ∈ jointSafe V
    · have h : ContDiffAt ℝ ∞ V z ∧ |V z| < 2 := by
        exact (show ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ V w ∧ |V w| < 2 from
          mem_interior_iff_mem_nhds.mp hz).self_of_nhds
      rw [abs_mul,abs_of_nonneg (hχ.bounds z).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ.bounds z).2).trans h.2.le
    · simp [(hχ.outside z hz).self_of_nhds]
  · intro z hz
    filter_upwards [hχ.inside z hz] with w hw
    simp [hw]


variable {V F X : ScalarFamily} {e t a : ℝ}

/-- Restricting a joint neighborhood to a fixed parameter preserves the
ambient two-variable regularity required in PlaneFlow.Path. -/
theorem safe_slice {p : Point} (hp : (e,p) ∈ jointSafe V) :
    p ∈ safe (slice V e) := by
  have hs : ∀ᶠ z in 𝓝 (e,p), ContDiffAt ℝ ∞ V z ∧ |V z| < 2 :=
    mem_interior_iff_mem_nhds.mp hp
  have hc : ContDiff ℝ ∞ (fun q : Point => (e,q)) := contDiff_const.prodMk contDiff_id
  refine mem_safe ?_ hs.self_of_nhds.2
  filter_upwards [(hc.continuous.tendsto p).eventually hs] with q hq
  exact hq.1.comp _ hc.contDiffAt

/-- Signed times are convenient for a neighborhood of the initial slice. -/
private theorem interval (s : ℝ) :
    uIcc 0 s = (fun r => r*s) '' Icc (0:ℝ) 1 := by
  rw [← segment_eq_uIcc,segment_eq_image']
  simp

private theorem tube {S : Set Triple} (hs : IsOpen S) (hc : Continuous X)
    (h : ∀ s ∈ uIcc 0 t, (e,s,X (e,s,a)) ∈ S) :
    ∀ᶠ p : Triple in 𝓝 (e,t,a), ∀ s ∈ uIcc 0 p.2.1, (p.1,s,X (p.1,s,p.2.2)) ∈ S := by
  let f := fun q : ℝ × Triple =>
    (q.2.1,q.1*q.2.2.1,X (q.2.1,q.1*q.2.2.1,q.2.2.2))
  have hf : Continuous f := by
    have ht := (continuous_fst (X := ℝ) (Y := Triple)).mul continuous_snd.snd.fst
    exact continuous_snd.fst.prodMk (ht.prodMk (hc.comp
      (continuous_snd.fst.prodMk (ht.prodMk continuous_snd.snd.snd))))
  obtain ⟨I,D,_,ho,hi,hd,hsub⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) (isCompact_singleton (x := (e,t,a)))
    (hs.preimage hf) (by
      rintro ⟨s,p⟩ ⟨hs',hp⟩
      change p = (e,t,a) at hp
      subst p
      exact h _ (by rw [interval]; exact ⟨s,hs',rfl⟩ : s*t ∈ uIcc 0 t))
  filter_upwards [ho.mem_nhds (hd rfl)] with p hp s hs'
  rw [interval] at hs'
  obtain ⟨r,hr,rfl⟩ := hs'
  exact hsub (show (r,p) ∈ I ×ˢ D from ⟨hi hr,hp⟩)

def position (V : ScalarFamily) (q : Triple) :=
  PlaneFlow.position (slice V q.1) q.2

def box (e t a : ℝ) := ({e} : Set ℝ) ×ˢ Icc 0 t ×ˢ Icc (a-2*t) (a+2*t)

theorem Flow.inside (h : Flow F X) {s : ℝ} (hs : s ∈ Icc 0 t) :
    (e,s,X (e,s,a)) ∈ box e t a := by
  have hy := h.section_flow e
  have hb := (hy.runs a 0 s).distance (fun _ _ => hy.global.bound _) hs.1
  simp only [h.origin,sub_zero,slice] at hb
  have hh := abs_le.mp hb
  refine ⟨rfl,hs,?_⟩
  constructor <;> linarith [hh.1,hh.2,hs.2]

/-- One cutoff represents the parameterized flow on an open neighborhood. -/
theorem patch (ht : 0 ≤ t) (hb : box e t a ⊆ jointSafe V) :
    ∃ F X, Flow F X ∧ ∀ᶠ p : Triple in 𝓝 (e,t,a),
      Travel (slice V p.1) p.2.1 p.2.2 (X p) := by
  have hk : IsCompact (box e t a) := isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨F,hf,hagree⟩ := cut_velocity hk hb
  obtain ⟨X,hx⟩ := hf.flow
  let S := jointSafe V ∩ interior {p | F p = V p}
  have hi (s : ℝ) (hs : s ∈ uIcc 0 t) : (e,s,X (e,s,a)) ∈ S := by
    rw [uIcc_of_le ht] at hs
    have hm := hx.inside (e := e) (a := a) hs
    exact ⟨hb hm,mem_interior_iff_mem_nhds.mpr (hagree _ hm)⟩
  refine ⟨F,X,hx,?_⟩
  filter_upwards [tube (isOpen_interior.inter isOpen_interior) hx.continuous hi] with p hp
  have hy := hx.section_flow p.1
  refine ⟨fun s => X (p.1,s,p.2.2),⟨⟨(hy.runs _ _ _).cont,?_⟩,
    fun s hs => safe_slice (hp s hs).1⟩,hx.origin _ _,rfl⟩
  intro s hs
  have he : F (p.1,s,X (p.1,s,p.2.2)) = V (p.1,s,X (p.1,s,p.2.2)) :=
    interior_subset (s := {p | F p = V p}) (hp s (Ioo_subset_Icc_self hs)).2
  have hode := hx.ode p.1 s p.2.2
  rw [he] at hode
  exact hode

theorem smooth (ht : 0 ≤ t) (hb : box e t a ⊆ jointSafe V) :
    ContDiffAt ℝ ∞ (position V) (e,t,a) := by
  obtain ⟨_,_,hx,hn⟩ := patch ht hb
  exact hx.smooth.contDiffAt.congr_of_eventuallyEq (hn.mono fun _ h => h.position_eq)

theorem travel (ht : 0 ≤ t) (hb : box e t a ⊆ jointSafe V) :
    Travel (slice V e) t a (position V (e,t,a)) := by
  obtain ⟨_,X,_,hn⟩ := patch ht hb
  have h : Travel (slice V e) t a (X (e,t,a)) := hn.self_of_nhds
  exact h.near.self_of_nhds

theorem origin (hb : (e,0,a) ∈ jointSafe V) : position V (e,0,a) = a := by
  have hi : box e 0 a ⊆ jointSafe V := by
    simpa [box] using hb
  obtain ⟨_,_,hx,hn⟩ := patch le_rfl hi
  exact hn.self_of_nhds.position_eq.trans (hx.origin _ _)

end
end MHDFourCusp.PlaneFlow.Parameter
