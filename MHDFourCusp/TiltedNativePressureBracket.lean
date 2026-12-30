import MHDFourCusp.TiltedNativePressureDrift
import MHDFourCusp.TiltedPressureBracket
import Mathlib.Tactic.Positivity

/-! On a genuine normalized MHD restart, the edge is recaptured in a
uniform pressure bracket. The result keeps both the root and the
quantitative normal derivative needed by the local pressure inverse. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullShear Set

theorem uniform_step_pressure_bracket {K : Set Aux}
    (hK : IsCompact K) (hsub : K ⊆ domain)
    (E r δ γ : ℝ) (hE : 0 ≤ E) (hr : 0 < r) (hδ : 0 < δ) (hγ : 0 < γ)
    (ell : State →L[ℝ] ℝ) :
    ∃ d > 0, d ≤ r/2 ∧
      ∀ (R : Space → ℝ) (g : Datum) (F : Extended), Step K r E R g F →
      ∀ (y : Space) (l u A B : ℝ), l < u →
      let P := fun s x => ell (extract F (event s (y+x • (Pi.single 0 1 : Space))))
      P 0 l ≤ A-δ → B+δ ≤ P 0 u →
      (∀ x ∈ Icc l u, γ ≤ deriv (P 0) x) →
      ∀ t ∈ Icc 0 d, (P t l ≤ A-δ/2 ∧ B+δ/2 ≤ P t u ∧
        (∀ x ∈ Icc l u, γ/2 ≤ deriv (P t) x)) ∧
        ∀ c ∈ Icc A B, ∃! x, x ∈ Ioo l u ∧ P t x = c := by
  let L := ell.comp (Aug.physical (E := State) (W := SlopeState))
  obtain ⟨M₀,h₀,M₁,h₁,hdrift⟩ := uniform_pressure_drifts hK hsub E hE L
  obtain ⟨d,hd,hdT,roots⟩ := TiltedPressureBracket.uniform_time
    (r/2) δ γ M₀ M₁ (half_pos hr) hδ hγ h₀ h₁
  refine ⟨d,hd,hdT,?_⟩
  intro R g F step y l u A B hlu
  dsimp only
  intro hl hu hder
  have ht (t : ℝ) (ht : t ∈ Icc 0 (r/2)) : t ∈ Ioo (-r) r :=
    ⟨(neg_lt_zero.mpr hr).trans_le ht.1,ht.2.trans_lt (half_lt_self hr)⟩
  have f (t : ℝ) (ht' : t ∈ Icc 0 (r/2)) (x : ℝ) :=
    hdrift r R g F step t (ht t ht') y x
  exact roots _ l u A B hlu hl hu hder
    (fun t ht' x _ => (f t ht' x).1)
    (fun x _ t ht' => (f t ht' x).2.1)
    (fun x _ t ht' => (f t ht' x).2.2)

/-- In the core the original tilted coordinate advances at rate g(y)
in the translated graph clock. The same positive tilted step works
for all transverse labels, as long as g has one upper bound. -/
theorem uniform_tilted_physical_roots {K : Set Aux}
    (hK : IsCompact K) (hsub : K ⊆ domain) (E r δ γ C : ℝ)
    (hE : 0 ≤ E) (hr : 0 < r) (hδ : 0 < δ) (hγ : 0 < γ) (hC : 0 ≤ C)
    (ell : State →L[ℝ] ℝ) :
    ∃ dt > 0, ∀ (R : Space → ℝ) (g : Datum) (F : Extended), Step K r E R g F →
      ∀ (a s₀ k : ℝ) (y : Space) (l u A B : ℝ), l < u → 0 ≤ k → k ≤ C →
      let line := fun x : ℝ => y+x • (Pi.single 0 1 : Space)
      let P := fun s x => ell (extract F (event s (line x)))
      (∀ x ∈ Icc l u, R (line x) = a+s₀*k) →
      P 0 l ≤ A-δ → B+δ ≤ P 0 u →
      (∀ x ∈ Icc l u, γ ≤ deriv (P 0) x) →
      ∀ h ∈ Icc 0 dt, ∀ c ∈ Icc A B, ∃! x,
        x ∈ Ioo l u ∧ ell (decode R F (event (a+(s₀+h)*k) (line x))) = c := by
  obtain ⟨d,hd,_,roots⟩ := uniform_step_pressure_bracket hK hsub E r δ γ hE hr hδ hγ ell
  let τ := d/(C+1)
  refine ⟨τ,by positivity,?_⟩
  intro R g F step a s₀ k y l u A B hlu hk hkC
  dsimp only
  intro hR hl hu hp h hh c hc
  have htime : h*k ∈ Icc 0 d := by
    refine ⟨mul_nonneg hh.1 hk,?_⟩
    have hd' : h*(C+1) ≤ d := (le_div_iff₀ (by positivity)).mp hh.2
    exact (mul_le_mul_of_nonneg_left (show k ≤ C+1 by linarith only [hkC]) hh.1).trans hd'
  have eq (x : ℝ) (hx : x ∈ Icc l u) :
      let z := y+x • (Pi.single 0 1 : Space)
      decode R F (event (a+(s₀+h)*k) z) = extract F (event (h*k) z) := by
    dsimp only
    rw [show event (a+(s₀+h)*k) (y+x • (Pi.single 0 1 : Space)) =
      shift R (event (h*k) (y+x • (Pi.single 0 1 : Space))) by
        rw [shift_event,hR x hx]
        congr 1
        ring, decode_shift]
  obtain ⟨x,hx,unique⟩ := (roots R g F step y l u A B hlu hl hu hp (h*k) htime).2 c hc
  exact ⟨x,⟨hx.1,by rw [eq x (Ioo_subset_Icc_self hx.1)]; exact hx.2⟩,
    fun y hy => unique y ⟨hy.1,by
      have hy' := hy.2
      rw [eq y (Ioo_subset_Icc_self hy.1)] at hy'
      exact hy'⟩⟩

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_step_pressure_bracket
#print axioms MHDFourCusp.MHD.GraphVector.uniform_tilted_physical_roots
