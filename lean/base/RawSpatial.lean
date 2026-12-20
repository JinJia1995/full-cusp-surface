import RawEntries

/-!
# The spacing factor in a state entry away from the label direction

When a derivative slot has no geometry input and the label slot is
zero, each term of the V, compatibility and K rows carries J. The
remaining coefficient is obtained by evaluating the same entry at
unit spacing. This also defines it smoothly where J vanishes.
-/

namespace Cusp.StripNorm.Frozen

open Frame Normal Column
open scoped ContDiff
noncomputable section

variable {κ ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- This holds for arbitrary derivative arrays with the stated two
vanishing conditions, including arrays with several nonzero slots. -/
theorem raw_spacing (c : Coeff ι E) (t a : κ) (y : ι → κ) (ξ : κ → Q ι E)
    (ha : ξ a = 0) (hg : ∀ k, (ξ k).2.1 = 0) :
    rawPart c t a y ξ = c.J • rawPart {c with J := 1} t a y ξ := by
  apply Prod.ext
  · simp [rawPart, rowError, StripNorm.direction, Coeff.along, Coeff.s,
      column, ha, hg, smul_sub, smul_add]
  · apply Prod.ext
    · funext i
      simp [rawPart, rowError, StripNorm.direction, column, ha, hg]
    · funext i
      simp [rawPart, rowError, StripNorm.direction, Coeff.D₀, Coeff.along, Coeff.s, column, hg]

/-- Keep U, K, V and W fixed. The primitive symbol arguments are unchanged. -/
def unitSpacing (z : Q ι E) : Q ι E := (z.1, (1, z.2.1.2), z.2.2)

theorem unitSpacing_smooth (z : Q ι E) : ContDiffAt ℝ ∞ unitSpacing z := by
  have hid : ContDiffAt ℝ ∞ (fun u : Q ι E => u) z := contDiffAt_id
  exact hid.fst.prodMk ((contDiffAt_const.prodMk hid.snd.fst.snd).prodMk hid.snd.snd)

theorem unitSpacing_regular {b : Symbols ι E} {z : Q ι E} (hb : b.RegularAt z) :
    b.RegularAt (unitSpacing z) :=
  ⟨hb.R, hb.Λ, hb.M, hb.D⟩

variable [FiniteDimensional ℝ E] [DecidableEq ι] [DecidableEq κ] [Fintype κ]

def spatialBase (b : Symbols ι E) (t a : κ) (y : ι → κ) (L : Output ι E →L[ℝ] ℝ)
    (l : κ) (i : HIndex ι E) (z : Q ι E) : ℝ :=
  entry b t a y L (l, .inl i) (unitSpacing z)

theorem spatialBase_smooth {b : Symbols ι E} (t a : κ) (y : ι → κ)
    (L : Output ι E →L[ℝ] ℝ) (l : κ) (i : HIndex ι E) {z : Q ι E}
    (hb : b.RegularAt z) : ContDiffAt ℝ ∞ (spatialBase b t a y L l i) z :=
  (entry_smooth t a y L (l, .inl i) (unitSpacing_regular hb)).comp z (unitSpacing_smooth z)

/-- The time direction is allowed. No inequality between the time and
transverse indices, or positivity of J, enters this factorization. -/
theorem spatial_entry (b : Symbols ι E) (t a : κ) (y : ι → κ)
    (L : Output ι E →L[ℝ] ℝ) (l : κ) (i : HIndex ι E) (hl : l ≠ a) (z : Q ι E) :
    entry b t a y L (l, .inl i) z = (b.coeff z).J * spatialBase b t a y L l i z := by
  let ξ : κ → Q ι E := Pi.single l (0, 0, hvec ι E i)
  have ha : ξ a = 0 := by simp [ξ, hl.symm]
  have hg (k : κ) : (ξ k).2.1 = 0 := by
    by_cases hk : k = l
    · subst k
      simp [ξ]
    · simp [ξ, hk]
  change L (rawPart (b.coeff z) t a y ξ) =
    (b.coeff z).J * L (rawPart {b.coeff z with J := 1} t a y ξ)
  rw [raw_spacing (b.coeff z) t a y ξ ha hg, map_smul, smul_eq_mul]

end
end Cusp.StripNorm.Frozen
