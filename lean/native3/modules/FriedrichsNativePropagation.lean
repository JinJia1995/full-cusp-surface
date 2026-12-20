import SlabSystem
import SlabFlow

namespace Cusp.LocalConstruction
open Set Strip Cusp.Cartesian
open scoped ContDiff
noncomputable section

variable {n : ℕ} {R : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → Cusp.LocalEnergy.Form E} {Ω H : Set E}

/-- Compare two actual smooth periodic solutions in a longitudinal
band. The speed is chosen from the compact state range, before the
solutions or the width of their initial agreement are chosen. -/
theorem native_band_comparison
    (hR : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    (sys : Cusp.Branch.Symmetric A D B Ω) (hH : IsCompact H) (hHΩ : H ⊆ Ω) :
    ∃ ν : ℝ, 0 ≤ ν ∧ ∀ (U V : Space n → E) (a b c : ℝ),
      ContDiff ℝ ∞ U → ContDiff ℝ ∞ V →
      (∀ j, Function.Periodic U (period j • e (some j.succ))) →
      (∀ j, Function.Periodic V (period j • e (some j.succ))) →
      (∀ x, time n x ∈ Ioo a b → U x ∈ H ∧ equation A D U x) →
      (∀ x, time n x ∈ Ioo a b → V x ∈ H ∧ equation A D V x) →
      c ∈ Ioo a b → ∀ x, time n x ∈ Ioo a b → ∀ η, 0 < η →
      (∀ y, time n y = c → |longitudinal n y-longitudinal n x| ≤ ν*|time n x-c|+η → U y = V y) →
      U x = V x := by
  obtain ⟨dir,C,F,normal,law,S,hW⟩ := slab_system hR period hp sys hH hHΩ
  let S₀ : Reg.System e none dir C B F 0 0 := {S with order := by decide}
  obtain ⟨ν,hν,hSpeed⟩ := S₀.speed_exists 0
  refine ⟨ν,hν.le,?_⟩
  intro U V a b c hu hv hpu hpv hU hV hc x hx η hη hEq
  let ax := axes hR period hp
  have hSpeed' : S₀.Speed ax.k ν := hSpeed
  have hfit : Icc (min c (time n x)) (max c (time n x)) ⊆ Ioo a b :=
    Icc_subset_Ioo (lt_min hc.1 hx.1) (max_lt hc.2 hx.2)
  refine Reg.propagate_band ax S₀ normal hSpeed' hν.le (axes_span (hr := hR) (hp := hp)) hu hv
    (fun j => by simpa only [ax,axes_period] using hpu j)
    (fun j => by simpa only [ax,axes_period] using hpv j)
    (hc.1.trans hc.2) (Ioo_subset_Icc_self hc) x (Ioo_subset_Icc_self hx) hη ?_ ?_ hEq
  · intro y hy _
    have hy' := hfit hy
    exact ⟨by change U y ∈ S.W; rw [hW]; exact (hU y hy').1,
      slab_solves_on law (fun z hz => (hU z hz).2) hy'⟩
  · intro y hy _
    have hy' := hfit hy
    exact ⟨by change V y ∈ S.W; rw [hW]; exact (hV y hy').1,
      slab_solves_on law (fun z hz => (hV z hz).2) hy'⟩

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.native_band_comparison
