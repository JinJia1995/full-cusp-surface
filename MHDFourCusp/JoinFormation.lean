import MHDFourCusp.JoinPlane

/-!
# The full endpoint statement on the union

The definition of formation identifies the five extended quantities
with the incoming field at every time below the terminal time, even
away from the strip of labels under study. On the union we replace
these values by the quantities of its own field. Agreement in the
physical region preserves the estimates, and we keep the original
terminal traces on the entire label line.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional.JoinedPlane
open Set Filter Topology MHD
open PlaneRays (X)
open PlaneEndpoint (J V G A)
open Localization.Profile

private def replace (τ : ℝ) (f F : FirstContact.Scalar) : FirstContact.Scalar :=
  fun t => if t < τ then f t else F t

private theorem past {τ t : ℝ} (ht : t < τ) (f F : FirstContact.Scalar) :
    replace τ f F t = f t := if_pos ht

private theorem top (τ : ℝ) (f F : FirstContact.Scalar) :
    replace τ f F τ = F τ := if_neg (lt_irrefl _)

namespace Trace

variable {d : Localization.Profile} {S : Set ℝ} {R : Set (ℝ × ℝ)}
  {D δ r g ε τ C a t : ℝ} {J₀ X₀ v₀ G₀ A₀ j x v b c : FirstContact.Scalar}

private theorem jets (h : d.JetRegion S D δ r g ε τ R J₀ X₀ v₀ G₀ A₀)
    (hj : ∀ q ∈ R, j q.1 q.2 = J₀ q.1 q.2)
    (hx : ∀ q ∈ R, x q.1 q.2 = X₀ q.1 q.2)
    (hv : ∀ q ∈ R, v q.1 q.2 = v₀ q.1 q.2)
    (hb : ∀ q ∈ R, b q.1 q.2 = G₀ q.1 q.2)
    (hc : ∀ q ∈ R, c q.1 q.2 = A₀ q.1 q.2) :
    d.JetRegion S D δ r g ε τ R (replace τ j J₀) (replace τ x X₀) (replace τ v v₀)
      (replace τ b G₀) (replace τ c A₀) ∧
    (∀ a, d.Cusp δ r g ε τ C J₀ X₀ v₀ G₀ a →
      d.Cusp δ r g ε τ C (replace τ j J₀) (replace τ x X₀) (replace τ v v₀)
        (replace τ b G₀) a) := by
  let I := Icc (d.time ε-δ) τ
  let H := Icc (d.a₀-r) (d.a₀+r)
  have eq (f F : FirstContact.Scalar) (he : ∀ q ∈ R, f q.1 q.2 = F q.1 q.2)
      (t) (ht : t ∈ I) (a) (ha : a ∈ H) : replace τ f F t a = F t a := by
    rcases ht.2.eq_or_lt with ht'|ht'
    · rw [ht',top]
    · rw [past ht']
      exact he (t,a) (h.base.common ⟨⟨ht.1,ht'⟩,ha⟩)
  have label (t) (ht : t ∈ I) (a) (ha : a ∈ Ioo (d.a₀-r) (d.a₀+r)) :
      replace τ j J₀ t =ᶠ[𝓝 a] J₀ t :=
    eventually_of_mem (Ioo_mem_nhds ha.1 ha.2) fun y hy => eq _ _ hj t ht y (Ioo_subset_Icc_self hy)
  have time (t) (ht : t ∈ Ioo (d.time ε-δ) τ) (a) (ha : a ∈ H) :
      (fun s => replace τ j J₀ s a) =ᶠ[𝓝 t] fun s => J₀ s a :=
    eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun y hy => eq _ _ hj y (Ioo_subset_Icc_self hy) a ha
  have hi := Ioo_mem_nhdsLT h.base.start
  have jp (q) (hq : q ∈ R) : replace τ j J₀ q.1 q.2 = J₀ q.1 q.2 := by
    rw [past (h.base.times q hq).2,hj q hq]
  have xp (q) (hq : q ∈ R) : replace τ x X₀ q.1 q.2 = X₀ q.1 q.2 := by
    rw [past (h.base.times q hq).2,hx q hq]
  have base : d.Region S D δ r ε τ R (replace τ j J₀) (replace τ x X₀) := by
    refine ⟨h.base.start,h.base.cap,h.base.times,h.base.labels,h.base.common,?_,?_,?_,?_,?_,?_⟩
    · intro q hq
      rw [jp q hq]
      exact h.base.positive q hq
    · intro q hq
      rw [jp q hq]
      exact h.base.spacing q hq
    · intro q hq
      rw [xp q hq]
      exact h.base.position q hq
    · intro m hm hm'
      exact h.base.continuation m hm fun q hq => (hm' q hq).trans_eq (jp q hq)
    · exact h.base.closedJ.congr fun q hq => eq _ _ hj q.1 hq.1 q.2 hq.2
    · exact h.base.closedX.congr fun q hq => eq _ _ hx q.1 hq.1 q.2 hq.2
  constructor
  · refine ⟨base,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t ht a ha
      have Ht : t ∈ I := Ioo_subset_Icc_self ht
      have Ha : a ∈ H := Ioo_subset_Icc_self ha
      have jet := h.jets t ht a ha
      constructor
      · rw [(label t Ht a ha).deriv_eq]
        exact jet.first
      · rw [(label t Ht a ha).deriv.deriv_eq]
        exact jet.second
      · rw [(time t ht a Ha).deriv_eq]
        exact jet.rate
      · rw [eq _ _ hv t Ht a Ha]
        exact jet.wave
      · rw [eq _ _ hb t Ht a Ha,eq _ _ hv t Ht a Ha,
          eq _ _ hj t Ht a Ha,eq _ _ hc t Ht a Ha]
        exact jet.ode.congr_of_eventuallyEq (time t ht a Ha)
    · rw [top]
      exact h.label
    · intro a ha
      rw [top]
      apply (h.first a ha).congr'
      filter_upwards [hi] with t ht
      exact (label t (Ioo_subset_Icc_self ht) a ha).deriv_eq.symm
    · intro a ha
      rw [top]
      apply (h.second a ha).congr'
      filter_upwards [hi] with t ht
      exact (label t (Ioo_subset_Icc_self ht) a ha).deriv.deriv_eq.symm
    · intro a ha
      rw [top]
      apply (h.wave a ha).congr'
      filter_upwards [hi] with t ht
      exact (eq _ _ hv t (Ioo_subset_Icc_self ht) a (Ioo_subset_Icc_self ha)).symm
    · intro a ha
      rw [top]
      apply (h.coef a ha).congr'
      filter_upwards [hi] with t ht
      exact (eq _ _ hb t (Ioo_subset_Icc_self ht) a (Ioo_subset_Icc_self ha)).symm
    · intro a ha
      rw [top]
      apply (h.weak a ha).congr'
      filter_upwards [hi] with t ht
      exact (eq _ _ hc t (Ioo_subset_Icc_self ht) a (Ioo_subset_Icc_self ha)).symm
  · intro a Hc
    refine ⟨Hc.early,Hc.interior,?_,Hc.shift,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [top]; exact Hc.location
    · rw [top]; exact Hc.zero
    · rw [top]; exact Hc.stationary
    · rw [top]; exact Hc.curvature
    · rw [top]; exact Hc.positive
    · rw [top τ b,top τ v]
      apply Hc.slope.congr_of_eventuallyEq
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.base.start)]
        with s hs h'
      exact eq _ _ hj s ⟨le_of_lt h',hs⟩ a (Ioo_subset_Icc_self Hc.interior)
      rw [top]
    · rw [top,top]; exact Hc.negative
    · rw [top,top]; exact Hc.slope_error
    · rw [top]; exact Hc.nonzero
    · rw [top]; exact Hc.amplitude
    · rw [top]; exact Hc.convex
    · rw [top]; exact Hc.unique
    · intro t ht y hy
      rw [(label t (Ioc_subset_Icc_self ht) y hy).deriv.deriv_eq]
      exact Hc.bending t ht y hy
    · intro t ht y hy
      rw [(time t ht y (Ioo_subset_Icc_self hy)).deriv_eq]
      exact Hc.compression t ht y hy

end Trace

variable {T : Family → ℝ → ℝ} {U : Family → PlaneRays.Profile}
  {K : Set State} {W : PlaneRays.Profile} {i j : Family}
  {S : Set ℝ} {R : Set (ℝ × ℝ)} {D δ r ε τ C : ℝ}

variable (h : JoinedPlane T U ε K W)
  (reaches : ∀ q ∈ R, 0 < q.1 ∧ Attained (T i) (U i) j q.1 q.2)
  (hf : PlaneEndpoint.Formation j 1 D δ r ε τ C S R (U i) (X (U i) j))
include h reaches hf

/-- Full transfer with the same terminal graph, state, location and constants. -/
theorem formation :
    PlaneEndpoint.Formation j 1 D δ r ε τ C S R W (X W j) := by
  obtain ⟨J₀,X₀,v₀,G₀,A₀,a,z,w,hp,htr,hj,hc,hv,hg,hi,_,_,hs,rest⟩ := hf
  have ht (q) (hq : q ∈ R) := (hj.base.times q hq).2
  have ha : ∀ᶠ t in 𝓝[<] τ, Attained (T i) (U i) j t a := by
    filter_upwards [Ioo_mem_nhdsLT hj.base.start] with t hh
    exact (reaches (t,a) (hj.base.common
      ⟨Ioo_subset_Ico_self hh,Ioo_subset_Icc_self hc.interior⟩)).2
  have he := Trace.jets (C := C) (j := J (X W j)) (x := Function.curry (X W j))
    (v := V j W (X W j)) (b := G j W (X W j)) (c := A j W (X W j)) hj
    (by
      intro q hq
      rw [hp.spacing q.1 (ht q hq)]
      exact (h.ray_spacing (reaches q hq).2 (reaches q hq).1).symm)
    (by
      intro q hq
      rw [hp.position q.1 (ht q hq)]
      exact ((h.ray_chart (reaches q hq).2 (reaches q hq).1).self_of_nhds).symm)
    (by
      intro q hq
      rw [hp.wave q.1 (ht q hq)]
      exact (h.ray_amplitude (reaches q hq).2 (reaches q hq).1).symm)
    (by
      intro q hq
      rw [hp.genuine q.1 (ht q hq)]
      exact congrArg (genuine j) (h.ray_pulled (reaches q hq).2).symm)
    (by
      intro q hq
      rw [hp.weak q.1 (ht q hq)]
      unfold A
      apply Finset.sum_congr rfl
      intro k _
      rw [h.ray_pulled (reaches q hq).2,h.ray_weak (reaches q hq).2 (reaches q hq).1 k])
  have incoming' := h.incoming ha hi
  refine ⟨replace τ (J (X W j)) J₀,replace τ (Function.curry (X W j)) X₀,
    replace τ (V j W (X W j)) v₀,replace τ (G j W (X W j)) G₀,replace τ (A j W (X W j)) A₀,
    a,z,w,?_,?_,he.1,he.2 a hc,?_⟩
  · constructor <;> intro t hlt <;> exact past hlt _ _
  · unfold Tracks
    simp only [top]
    exact htr
  · simp only [top]
    exact ⟨hv,hg,incoming',incoming'.coefficient,incoming'.coefficient_ne,h.singular ha hs,rest⟩

theorem formation_boundary :
    ∃ a x, T i x = τ ∧ unionTop T x = τ ∧ PlaneEndpoint.Singular W (X W j) a τ x := by
  obtain ⟨_,X₀,_,_,_,a,_,_,_,_,hj,hc,_,_,_,_,_,hs,_⟩ := hf
  have ha : ∀ᶠ t in 𝓝[<] τ, Attained (T i) (U i) j t a := by
    filter_upwards [Ioo_mem_nhdsLT hj.base.start] with t hh
    exact (reaches (t,a) (hj.base.common
      ⟨Ioo_subset_Ico_self hh,Ioo_subset_Icc_self hc.interior⟩)).2
  have he := h.boundary (F := X (U i) j) (i := i) (ha.mono fun _ hy => hy.below) hs
  exact ⟨a,X₀ τ a,he.1,he.2,h.singular ha hs⟩

end MHDFourCusp.Regional.JoinedPlane
end
