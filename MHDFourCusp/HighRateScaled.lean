import MHDFourCusp.HighRateTime
import MHDFourCusp.HighTraceBudget

/-!
# The rate bound from a scaled direct energy estimate

The collar and direct bounds are imposed only on weakly compressed
prefixes of length at most 2 ε⁵⁰. The trace estimate then improves
the rate on the full cell. The same trace cost works for every order
at least sixteen, every smooth cut and every admissible amplitude.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Set Filter Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.CartesianEnergy (bottom top)
open MHD.PressureWord.Top (Tube μ dJ)
open MHD.PressureWord.TerminalTrace (through Controlled)
open ClockVariation

variable {i : Family} {B b : Box} {f g : PressureRows.Chart} {v : ℝ → ℝ}
  {δ ε K A M Y : ℝ} {n : ℕ}

structure Result (i : Family) (B : Box) (f : PressureRows.Chart) (v : ℝ → ℝ) (ε Y : ℝ) : Prop where
  strict : B.On (fun x => -dJ f x .t ∈ inside (fraction i*ε))
  tube : ∃ r R D, Tube B f v rest r R D (fraction i*ε)
  trace : Controlled B f (fraction i*ε) (Y/ε)
  drift : ∀ s ∈ Icc B.start B.stop, ∀ z ∈ Icc B.lo B.hi,
    |jet [none] f.J (event s z) - jet [none] f.J (event B.start z)| ≤ ε^5

/-- The two alternative time tests keep the statement useful even for
a strip with no known minimizing label on the incoming face. -/
def Short (i : Family) (B : Box) (f : PressureRows.Chart) (ε : ℝ) :=
  B.stop-B.start ≤ 2*ε^50 ∨ μ B f B.start ≤ (51/50)*i.k*ε^51

theorem Short.prefix (h : Short i B f ε) (he : 0 < ε) {s : ℝ} (hs : s ∈ Icc B.start B.stop)
    (hT : ∃ r R D, Tube (through B s hs.1) f v rest r R D (fraction i*ε)) :
    s-B.start ≤ 2*ε^50 := by
  rcases h with hl|h₀
  · exact (sub_le_sub_right hs.2 _).trans hl
  obtain ⟨_,_,_,ht⟩ := hT
  exact (duration ht h₀).le.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_pos he _).le)

theorem InitialRate.finish (h : InitialRate i B f ε K)
    (hs : Strip B f v) (he : 0 < ε) (hm : K*ε^2 + ε^5 < ε*i.k/50)
    (hl : Short i B f ε)
    (hy : TerminalTrace.radius (fraction i*ε) (Y/ε) (2*ε^50) ≤ ε^5)
    (hctrl : ∀ t, ∀ ht : t ∈ Icc B.start B.stop, t-B.start ≤ 2*ε^50 →
      (∃ r R D, Tube (through B t ht.1) f v rest r R D (fraction i*ε)) →
      Controlled (through B t ht.1) f (fraction i*ε) (Y/ε)) :
    Result i B f v ε Y := by
  have step (s) (ht : s ∈ Icc B.start B.stop)
      (hT : ∃ r R D, Tube (through B s ht.1) f v rest r R D (fraction i*ε)) (z)
      (hz : z ∈ Icc B.lo B.hi) :
      |jet [none] f.J (event s z) - jet [none] f.J (event B.start z)| ≤ ε^5 := by
    have hh := hl.prefix he ht hT
    exact (prefix_change (hctrl s ht hh hT) hh (α := [none]) (by decide) ⟨z,hz⟩).trans hy
  have h₁ := h.improved hs he hm step
  obtain ⟨r,R,D,h₂⟩ := tube_of_band hs (mul_pos (fraction_pos i) he) h.upper
    (fun t ht z hz => Ioo_subset_Icc_self (h₁ t ht z hz))
  have h₃ (t) (ht : t ∈ Icc B.start B.stop) :
      ∃ r R D, Tube (through B t ht.1) f v rest r R D (fraction i*ε) :=
    ⟨r,R,D,Restriction.tube h₂ ht⟩
  have ht := right_mem_Icc.mpr B.time
  exact ⟨h₁,⟨r,R,D,h₂⟩,hctrl _ ht (hl.prefix he ht (h₃ _ ht)) (h₃ _ ht),
    fun s hs => step s hs (h₃ s hs)⟩

def Scaled (B : Box) (f : PressureRows.Chart) (n : ℕ) (A M ε : ℝ) :=
  (∀ s ∈ Icc B.start B.stop, Sobolev.Collar B f n A s) ∧
    ∀ s ∈ Icc B.start B.stop, ε^2 * Hierarchy.direct B f n s ≤ M

theorem Scaled.prefix (h : Scaled B f n A M ε) {s : ℝ} (hs : s ∈ Icc B.start B.stop) :
    Scaled (through B s hs.1) f n A M ε :=
  ⟨Restriction.collar h.1 hs,fun t ht => h.2 t ⟨ht.1,ht.2.trans hs.2⟩⟩

theorem scaled_prefixes (i : Family) (δ : ℝ) (hd : 0 < δ) (K A M : ℝ) :
    ∃ Y > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {B : Box} {f : PressureRows.Chart} {v : ℝ → ℝ} {n : ℕ},
      B.lo = bottom δ → B.hi = top δ → 16 ≤ n → Strip B f v →
      InitialRate i B f ε K → Short i B f ε →
      (∀ t, ∀ ht : t ∈ Icc B.start B.stop, t-B.start ≤ 2*ε^50 →
        (∃ r R D, Tube (through B t ht.1) f v rest r R D (fraction i*ε)) →
        Scaled (through B t ht.1) f n A M ε) →
      Result i B f v ε Y := by
  obtain ⟨Y,hY,hc⟩ := trace_extensions_scaled δ hd A M
  refine ⟨Y,hY,?_⟩
  filter_upwards [margin i K,trace_radius_small i Y,Ioc_mem_nhdsGT zero_lt_one]
    with ε hm hy he
  intro B f v n hl hh hn hs h₀ ht hd'
  refine h₀.finish hs he.1 hm ht hy ?_
  intro s hS hlen hT
  obtain ⟨ha,hM⟩ := hd' s hS hlen hT
  obtain ⟨_,_,_,hTube⟩ := hT
  exact hc he.1 he.2 hl hh hn hTube ha hM

theorem scaled (i : Family) (δ : ℝ) (hd : 0 < δ) (K A M : ℝ) :
    ∃ Y > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {B : Box} {f : PressureRows.Chart} {v : ℝ → ℝ} {n : ℕ},
      B.lo = bottom δ → B.hi = top δ → 16 ≤ n → Strip B f v →
      InitialRate i B f ε K → Short i B f ε →
      (∀ s ∈ Icc B.start B.stop, Sobolev.Collar B f n A s) →
      (∀ s ∈ Icc B.start B.stop, ε^2 * Hierarchy.direct B f n s ≤ M) →
      Result i B f v ε Y := by
  obtain ⟨Y,hY,hh⟩ := scaled_prefixes i δ hd K A M
  refine ⟨Y,hY,?_⟩
  filter_upwards [hh] with ε h
  intro B f v n hl hh hn hs h₀ ht ha hM
  exact h hl hh hn hs h₀ ht (fun _ hS _ _ => (Scaled.prefix ⟨ha,hM⟩ hS))

end MHDFourCusp.Terminal.EntranceCell.Compression
end
