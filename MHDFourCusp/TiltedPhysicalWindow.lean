import MHDFourCusp.TiltedNativePressureBracket

/-! The identified pressure roots are regular in physical space,
not merely unique roots in the auxiliary graph clock. On a fixed
transverse section the physical and graph-clock pressure functions
agree on an open longitudinal interval. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Set Filter
open scoped Topology

/-- The cut is flat in the longitudinal direction on the bracket.
Transport the entire pressure window and its interior derivative. -/
theorem uniform_tilted_physical_window {K : Set Aux}
    (hK : IsCompact K) (hsub : K ⊆ domain) (E r δ γ C : ℝ)
    (hE : 0 ≤ E) (hr : 0 < r) (hδ : 0 < δ) (hγ : 0 < γ) (hC : 0 ≤ C)
    (ell : State →L[ℝ] ℝ) :
    ∃ τ > 0, τ * C ≤ r/2 ∧
      ∀ (R : Space → ℝ) (g : Datum) (F : Extended), Step K r E R g F →
      ∀ (a s₀ k : ℝ) (y : Space) (l u A B : ℝ), l < u → 0 ≤ k → k ≤ C →
      let line := fun x : ℝ => y+x • (Pi.single 0 1 : Space)
      let P := fun s x => ell (extract F (event s (line x)))
      let Q := fun h x => ell (decode R F (event (a+(s₀+h)*k) (line x)))
      (∀ x ∈ Icc l u, R (line x) = a+s₀*k) →
      P 0 l ≤ A-δ → B+δ ≤ P 0 u →
      (∀ x ∈ Icc l u, γ ≤ deriv (P 0) x) →
      ∀ h ∈ Icc 0 τ, (Q h l ≤ A-δ/2 ∧ B+δ/2 ≤ Q h u ∧
        (∀ x ∈ Ioo l u, γ/2 ≤ deriv (Q h) x)) ∧
        ∀ c ∈ Icc A B, ∃! x, x ∈ Ioo l u ∧ Q h x = c := by
  obtain ⟨d,hd,hdr,roots⟩ := uniform_step_pressure_bracket hK hsub E r δ γ hE hr hδ hγ ell
  let τ := d/(C+1)
  have hC1 : 0 < C+1 := by linarith
  have htau : 0 < τ := div_pos hd hC1
  have hτd : τ*(C+1)=d := div_mul_cancel₀ _ hC1.ne'
  have hτC : τ*C ≤ d := by linarith only [hτd,htau]
  refine ⟨τ,htau,hτC.trans hdr,?_⟩
  intro R g F step a s₀ k y l u A B hlu hk hkC
  dsimp only
  intro hR hl hu hp h hh
  have htime : h*k ∈ Icc 0 d :=
    ⟨mul_nonneg hh.1 hk,(mul_le_mul hh.2 hkC hk htau.le).trans hτC⟩
  let P : ℝ → ℝ := fun x => ell (extract F (event (h*k) (y+x • (Pi.single 0 1 : Space))))
  let Q : ℝ → ℝ := fun x => ell (decode R F (event (a+(s₀+h)*k)
    (y+x • (Pi.single 0 1 : Space))))
  have e (x : ℝ) (hx : x ∈ Icc l u) : Q x = P x := by
    dsimp only [P,Q]
    rw [show event (a+(s₀+h)*k) (y+x • (Pi.single 0 1 : Space)) =
      shift R (event (h*k) (y+x • (Pi.single 0 1 : Space))) by
        rw [shift_event,hR x hx]
        ring_nf,decode_shift]
  have er (x : ℝ) (hx : x ∈ Ioo l u) : Q =ᶠ[𝓝 x] P := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact e z (Ioo_subset_Icc_self hz)
  obtain ⟨⟨hL,hU,hD⟩,hroots⟩ := roots R g F step y l u A B hlu hl hu hp (h*k) htime
  change (Q l ≤ A-δ/2 ∧ B+δ/2 ≤ Q u ∧
    (∀ x ∈ Ioo l u, γ/2 ≤ deriv Q x)) ∧ _
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [e l (left_mem_Icc.mpr hlu.le)]; exact hL
  · rw [e u (right_mem_Icc.mpr hlu.le)]; exact hU
  · intro x hx
    rw [(er x hx).deriv_eq]
    exact hD x (Ioo_subset_Icc_self hx)
  · intro c hc
    obtain ⟨x,hx,huniq⟩ := hroots c hc
    exact ⟨x,⟨hx.1,(e x (Ioo_subset_Icc_self hx.1)).trans hx.2⟩,
      fun z hz => huniq z ⟨hz.1,(e z (Ioo_subset_Icc_self hz.1)).symm.trans hz.2⟩⟩

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_tilted_physical_window
