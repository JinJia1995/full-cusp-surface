import Strip
import Spatial

/-!
# Time derivative of the energy in a periodic cell

The hypotheses on the density and its rate refer only to the closed time
slab and the closed spatial cell. To apply `Spatial.Density.mass_right` at
the first time as well, extend the density backwards along its tangent.
At the upper end only continuity is needed. The spatial measure on the
subtype is the pullback of volume by the inclusion of the cell.
-/

namespace Cusp.Cell

open Set MeasureTheory Filter
open scoped Topology
open Strip

variable {A B t : ℝ}

noncomputable def clip (A B u : ℝ) := min (max A u) B

theorem clip_mem (h : A ≤ B) (u : ℝ) : clip A B u ∈ Icc A B :=
  ⟨le_min (le_max_left _ _) h, min_le_right _ _⟩

theorem clip_eq (ht : t ∈ Icc A B) : clip A B t = t := by
  rw [clip, max_eq_right ht.1, min_eq_left ht.2]

noncomputable def extend (A B : ℝ) (v r : ℝ → ℝ) (u : ℝ) :=
  v (clip A B u) + (min u A - A) * r A

theorem extend_eq (v r : ℝ → ℝ) (ht : t ∈ Icc A B) : extend A B v r t = v t := by
  simp [extend, clip_eq ht, min_eq_right ht.1]

theorem extend_deriv {v r : ℝ → ℝ} (ht : t ∈ Ico A B)
    (hd : HasDerivWithinAt v (r t) (Icc A B) t) :
    HasDerivAt (extend A B v r) (r (clip A B t)) t := by
  have hu := Ico_subset_Icc_self ht
  rw [clip_eq hu]
  have hright := hd.congr_of_mem (fun _ hu' => extend_eq v r hu') hu
  rcases ht.1.eq_or_lt with h | h
  · subst t
    have hlin : HasDerivAt (fun s => (s - A) * r A + v A) (r A) A := by
      simpa using ((((hasDerivAt_id' A).sub_const A).mul_const (r A)).add_const (v A))
    have hleft : HasDerivWithinAt (extend A B v r) (r A) (Iic A) A := by
      refine hlin.hasDerivWithinAt.congr_of_mem ?_ (mem_Iic.mpr le_rfl)
      intro u hu'
      have hle : u ≤ A := hu'
      rw [extend, clip, max_eq_left hle, min_eq_left hu.2, min_eq_left hle, add_comm]
    apply (hleft.union hright).hasDerivAt
    apply mem_of_superset (Iio_mem_nhds ht.2)
    intro s hs
    rcases le_total s A with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_of_lt hs⟩
  · exact hright.hasDerivAt (Icc_mem_nhds h ht.2)

variable {n : ℕ} {a b : Point n} {e rate : ℝ → Point n → ℝ}

/-- On a closed time slab we allow a one-sided pointwise derivative at A.
The rate extends continuously to B, where no derivative is prescribed. -/
structure Regular (A B : ℝ) (a b : Point n) (e rate : ℝ → Point n → ℝ) : Prop where
  joint : ContinuousOn (fun p : ℝ × Point n => e p.1 p.2) (Icc A B ×ˢ Icc a b)
  speed : ContinuousOn (fun p : ℝ × Point n => rate p.1 p.2) (Icc A B ×ˢ Icc a b)
  deriv : ∀ u ∈ Ico A B, ∀ x ∈ Icc a b,
    HasDerivWithinAt (fun s => e s x) (rate u x) (Icc A B) u

theorem continuous_clip {f : ℝ → Point n → ℝ} (hAB : A ≤ B)
    (hf : ContinuousOn (fun p : ℝ × Point n => f p.1 p.2) (Icc A B ×ˢ Icc a b)) :
    Continuous (fun p : ℝ × Icc a b => f (clip A B p.1) p.2) := by
  have h : Continuous (fun p : ℝ × Icc a b => (clip A B p.1, (p.2 : Point n))) :=
    ((continuous_const.max continuous_fst).min continuous_const).prodMk
      (continuous_subtype_val.comp continuous_snd)
  exact hf.comp_continuous h (fun p => ⟨clip_mem hAB _, p.2.property⟩)

/-- Restrict space to the compact subtype and extend time to the real line. -/
noncomputable def Regular.density (h : Regular A B a b e rate) (hAB : A ≤ B) :
    Spatial.Density (Icc a b) A B where
  val u x := extend A B (fun s => e s x) (fun s => rate s x) u
  rate u x := rate (clip A B u) x
  joint := by
    have hA : Continuous (fun p : ℝ × Icc a b => rate A p.2) := by
      have hpr : Continuous (fun p : ℝ × Icc a b => (A, (p.2 : Point n))) :=
        continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)
      exact h.speed.comp_continuous hpr (fun p => ⟨⟨le_rfl, hAB⟩, p.2.property⟩)
    exact (continuous_clip hAB h.joint).add
      (((continuous_fst.min continuous_const).sub continuous_const).mul hA)
  speed := continuous_clip hAB h.speed
  deriv u hu x := extend_deriv (r := fun s => rate s x) hu (h.deriv u hu x x.property)

noncomputable def cellVolume (a b : Point n) : Measure (Icc a b) :=
  Measure.comap Subtype.val volume

instance cellVolume_finite (a b : Point n) : IsFiniteMeasure (cellVolume a b) where
  measure_univ_lt_top := by
    unfold cellVolume
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, image_univ,
      Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top

theorem Regular.mass_eq (h : Regular A B a b e rate) (hAB : A ≤ B)
    (ht : t ∈ Icc A B) :
    (∫ x in Icc a b, e t x) =
      Spatial.Density.mass (cellVolume a b) (h.density hAB) t := by
  rw [← integral_subtype_comap measurableSet_Icc (e t)]
  simp only [Spatial.Density.mass, density, extend_eq _ _ ht, cellVolume]

theorem Regular.change_eq (h : Regular A B a b e rate) (hAB : A ≤ B)
    (ht : t ∈ Icc A B) :
    (∫ x in Icc a b, rate t x) =
      Spatial.Density.change (cellVolume a b) (h.density hAB) t := by
  rw [← integral_subtype_comap measurableSet_Icc (rate t)]
  simp only [Spatial.Density.change, density, clip_eq ht, cellVolume]

/-- Differentiation of the restricted integral on the original ambient space. -/
theorem Regular.integral_right (h : Regular A B a b e rate) (ht : t ∈ Ico A B) :
    HasDerivWithinAt (fun u => ∫ x in Icc a b, e u x)
      (∫ x in Icc a b, rate t x) (Ici t) t := by
  have hAB := ht.1.trans ht.2.le
  rw [h.change_eq hAB (Ico_subset_Icc_self ht)]
  apply (Spatial.Density.mass_right (cellVolume a b) (h.density hAB) ht).congr_of_eventuallyEq_of_mem
  · filter_upwards [Ico_mem_nhdsGE_of_mem ht] with s hs
    exact h.mass_eq hAB (Ico_subset_Icc_self hs)
  · exact mem_Ici.mpr le_rfl


/-- The spatial integral is continuous up to both endpoints. -/
theorem Regular.integral_continuous (h : Regular A B a b e rate) (hAB : A ≤ B) :
    ContinuousOn (fun u => ∫ x in Icc a b, e u x) (Icc A B) := by
  apply (Spatial.Density.mass_cont (cellVolume a b) (h.density hAB)).continuousOn.congr
  intro t ht
  exact h.mass_eq hAB ht

/-- A continuous, time-independent spatial weight multiplies both the
density and its time derivative. -/
theorem Regular.weighted (h : Regular A B a b e rate) {w : Point n → ℝ}
    (hw : ContinuousOn w (Icc a b)) :
    Regular A B a b (fun s x => w x * e s x) (fun s x => w x * rate s x) := by
  have hw' : ContinuousOn (fun p : ℝ × Point n => w p.2) (Icc A B ×ˢ Icc a b) :=
    hw.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  exact ⟨hw'.mul h.joint, hw'.mul h.speed,
    fun u hu x hx => (h.deriv u hu x hx).const_mul (w x)⟩

/-- Section 9, with the right time derivative of the actual cutoff energy.
The spatial assumptions on the source and flux are needed only at time t.
The transverse terms cancel on opposite faces of the period cell. -/
theorem right_balance {j : Fin (n+1)} {χ χ' : ℝ → ℝ}
    {P : Point n → Point n} {DP : Point n → Point n →L[ℝ] Point n}
    {source : Point n → ℝ}
    (h : Regular A B a b e rate) (ht : t ∈ Ico A B)
    (hab : a ≤ b) (ha : χ (a j) = 0) (hb : χ (b j) = 0)
    (hχ : ∀ u ∈ Icc (a j) (b j), HasDerivAt χ (χ' u) u)
    (hcχ : ContinuousOn χ' (Icc (a j) (b j)))
    (hP : ∀ x ∈ Icc a b, HasFDerivAt P (DP x) x)
    (hp : TransversePeriodic a b j P)
    (hs : ContinuousOn source (Icc a b))
    (hbal : ∀ x ∈ Icc a b, rate t x + divergence (DP x) = source x) :
    HasDerivWithinAt (fun u => ∫ x in Icc a b, χ (x j) ^ 2 * e u x)
      ((∫ x in Icc a b, χ (x j) ^ 2 * source x) +
        ∫ x in Icc a b, 2 * χ (x j) * χ' (x j) * P x j) (Ici t) t := by
  have hrate : ContinuousOn (rate t) (Icc a b) :=
    h.speed.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨Ico_subset_Icc_self ht, hx⟩)
  have hw : ContinuousOn (fun x : Point n => χ (x j)) (Icc a b) :=
    (HasDerivAt.continuousOn hχ).comp (continuous_apply j).continuousOn
      (fun _ hx => ⟨hx.1 j, hx.2 j⟩)
  rw [← integrated_balance hab ha hb hχ hcχ hP hp hrate hs hbal]
  exact (h.weighted (hw.pow 2)).integral_right ht

end Cusp.Cell
