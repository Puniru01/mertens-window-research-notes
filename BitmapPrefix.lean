import PrimeCountMillion

namespace PackedSieve

theorem countBits_primeBitmap_prefix (N x : Nat) (ps : List Nat) (hN : 1 ≤ N)
    (hx : x ≤ N) (hps : ∀ p ∈ ps, 2 ≤ p)
    (hcover : ∀ p, Nat.Prime p → p^2 ≤ N → p ∈ ps) :
    countBits (x+1) (primeBitmap N ps) = Nat.primeCounting x := by
  rw [countBits_eq_count, Nat.count_eq_card_filter_range]
  calc
    ((Finset.range (x+1)).filter (fun j => Nat.testBit (primeBitmap N ps) j = true)).card
        = (Nat.primesLE x).card := by
      apply congrArg Finset.card
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE,
        primeBitmap_testBit N j ps hN hps hcover, decide_eq_true_eq]
      constructor
      · rintro ⟨hj, _, hp⟩
        exact ⟨by omega, hp⟩
      · rintro ⟨hj, hp⟩
        exact ⟨by omega, by omega, hp⟩
    _ = Nat.primeCounting x := Nat.primesLE_card_eq_primeCounting x

theorem treeCount_primeBitmap_prefix (N x d : Nat) (ps : List Nat) (hN : 1 ≤ N)
    (hx : x ≤ N) (hsize : x+1 ≤ 2^(d+3)) (hps : ∀ p ∈ ps, 2 ≤ p)
    (hcover : ∀ p, Nat.Prime p → p^2 ≤ N → p ∈ ps) :
    treeCount d (Nat.mod (primeBitmap N ps) (2^(x+1))) = Nat.primeCounting x := by
  rw [treeCount_correct, countBits_eq_count, Nat.count_eq_card_filter_range]
  calc
    ((Finset.range (2^(d+3))).filter
      (fun j => Nat.testBit (Nat.mod (primeBitmap N ps) (2^(x+1))) j = true)).card
        = (Nat.primesLE x).card := by
      apply congrArg Finset.card
      ext j
      have ht : Nat.testBit (Nat.mod (primeBitmap N ps) (2^(x+1))) j =
          (decide (j < x+1) && Nat.testBit (primeBitmap N ps) j) :=
        Nat.testBit_mod_two_pow (primeBitmap N ps) (x+1) j
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE]
      rw [ht, primeBitmap_testBit N j ps hN hps hcover]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hj, _, hp⟩
        exact ⟨by omega, hp⟩
      · rintro ⟨hj, hp⟩
        exact ⟨by omega, by omega, by omega, hp⟩
    _ = Nat.primeCounting x := Nat.primesLE_card_eq_primeCounting x

theorem certified_million_prefix (x d : Nat) (hx : x ≤ 1000000)
    (hsize : x+1 ≤ 2^(d+3)) :
    treeCount d (Nat.mod (primeBitmap 1000000 primeTable1000) (2^(x+1))) =
      Nat.primeCounting x :=
  treeCount_primeBitmap_prefix 1000000 x d primeTable1000 (by decide) hx hsize
    primeTable1000_lower primeTable1000_cover

#print axioms certified_million_prefix

end PackedSieve
