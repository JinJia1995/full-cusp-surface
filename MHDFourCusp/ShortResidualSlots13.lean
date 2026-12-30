import Mathlib

/-! Selection of the unretained residual when smallness reaches the whole
low range, i.e. through order thirteen. -/
namespace DotMHD

theorem retain_low_residual13 {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (d : ι → ℕ) {j k : ι}
    (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) (hkpos : 0 < d k)
    (hcard : (S.filter fun a => 14 ≤ d a).card < 2) :
    ∃ r ∈ S, 0 < d r ∧ (∀ l ∈ S.erase r, d l < 14) ∧
      (j ≠ r ∧ d j ≤ 13 ∨ k ≠ r ∧ d k ≤ 13) := by
  let H := S.filter (fun a => 14 ≤ d a)
  have hH : H.card ≤ 1 := by change H.card < 2 at hcard; omega
  by_cases h : H.Nonempty
  · obtain ⟨r,hr⟩ := h
    have hmem := Finset.mem_filter.mp hr
    have huniq (l : ι) (hl : l ∈ H) : l = r :=
      Finset.card_le_one.mp hH l hl r hr
    have hlo (l : ι) (hl : l ∈ S.erase r) : d l < 14 := by
      exact lt_of_not_ge (fun hh => (Finset.mem_erase.mp hl).1
        (huniq l (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hl,hh⟩)))
    refine ⟨r,hmem.1,by omega,hlo,?_⟩
    by_cases hjr : j = r
    · have hkr : k ≠ r := fun he => hjk (hjr.trans he.symm)
      exact Or.inr ⟨hkr,by have := hlo k (Finset.mem_erase.mpr ⟨hkr,hk⟩); omega⟩
    · exact Or.inl ⟨hjr,by have := hlo j (Finset.mem_erase.mpr ⟨hjr,hj⟩); omega⟩
  · have hlo (l : ι) (hl : l ∈ S) : d l < 14 := by
      exact lt_of_not_ge (fun hh => h ⟨l,Finset.mem_filter.mpr ⟨hl,hh⟩⟩)
    exact ⟨k,hk,hkpos,fun l hl => hlo l (Finset.mem_of_mem_erase hl),
      Or.inl ⟨hjk,by have := hlo j hj; omega⟩⟩

end DotMHD
#print axioms DotMHD.retain_low_residual13
