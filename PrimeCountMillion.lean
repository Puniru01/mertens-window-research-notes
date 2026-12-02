import Mathlib.NumberTheory.PrimeCounting

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- GeometricMask

namespace PackedSieve

def repunit (b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => b * repunit b k + 1

theorem repunit_identity (t k : Nat) :
    (t + 1) ^ k = t * repunit (t + 1) k + 1 := by
  induction k with
  | zero => simp [repunit]
  | succ k ih =>
    rw [Nat.pow_succ', ih, repunit]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem repunit_closed (b k : Nat) (hb : 1 < b) :
    repunit b k = (b ^ k - 1) / (b - 1) := by
  have h := repunit_identity (b - 1) k
  have hbase : b - 1 + 1 = b := by omega
  rw [hbase] at h
  rw [h, Nat.add_sub_cancel, Nat.mul_div_cancel_left]
  omega

theorem repunit_testBit (p k j : Nat) (hp : 0 < p) :
    Nat.testBit (repunit (2 ^ p) k) j = decide (p ∣ j ∧ j < p * k) := by
  induction k generalizing j with
  | zero => simp [repunit]
  | succ k ih =>
    have hpow : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
    rw [repunit, Nat.testBit_two_pow_mul_add _ hpow]
    by_cases hj : j < p
    · rw [if_pos hj]
      have hone : Nat.testBit 1 j = decide (j = 0) := by
        simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := j))
      rw [hone]
      apply decide_eq_decide.mpr
      constructor
      · intro hz
        subst j
        simp [Nat.mul_pos hp (Nat.succ_pos k)]
      · intro h
        by_cases hz : j = 0
        · exact hz
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h.1
          omega
    · rw [if_neg hj, ih]
      have hge : p ≤ j := by omega
      have hd : p ∣ j - p ↔ p ∣ j :=
        Nat.dvd_sub_iff_left hge (Nat.dvd_refl p)
      have ht : j - p < p * k ↔ j < p * (k + 1) := by
        rw [Nat.mul_succ]
        omega
      simp only [hd, ht]

theorem geometric_mask_testBit (p k j : Nat) (hp : 0 < p) :
    Nat.testBit ((2 ^ (p * k) - 1) / (2 ^ p - 1)) j =
      decide (p ∣ j ∧ j < p * k) := by
  rw [Nat.pow_mul, ← repunit_closed (2 ^ p) k (Nat.one_lt_two_pow (by omega))]
  exact repunit_testBit p k j hp


end PackedSieve

-- TreeCountCorrect

namespace PackedSieve

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => countBits k x + (Nat.testBit x k).toNat

def byteLut : Nat := 95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224

def byteCount (x : Nat) : Nat :=
  Nat.mod (byteLut >>> (4 * Nat.mod x 256)) 16

def treeCount : Nat → Nat → Nat
  | 0, x => byteCount x
  | d + 1, x =>
    let width := 2 ^ (d + 3)
    treeCount d (Nat.mod x (2 ^ width)) + treeCount d (x >>> width)

theorem countBits_congr (k x y : Nat)
    (h : ∀ j, j < k → Nat.testBit x j = Nat.testBit y j) :
    countBits k x = countBits k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [countBits, countBits, ih (fun j hj => h j (by omega)), h k (by omega)]

theorem countBits_mod (k x : Nat) :
    countBits k (Nat.mod x (2 ^ k)) = countBits k x := by
  apply countBits_congr
  intro j hj
  have hh : Nat.testBit (Nat.mod x (2 ^ k)) j = (decide (j < k) && Nat.testBit x j) :=
    Nat.testBit_mod_two_pow x k j
  rw [decide_eq_true hj, Bool.true_and] at hh
  exact hh

theorem countBits_add (k l x : Nat) :
    countBits (k + l) x = countBits k x + countBits l (x >>> k) := by
  induction l with
  | zero => simp [countBits]
  | succ l ih =>
    rw [Nat.add_succ, countBits, ih, countBits, Nat.testBit_shiftRight]
    omega

theorem byteCount_small : ∀ x : Fin 256, byteCount x.val = countBits 8 x.val := by
  decide +kernel

theorem byteCount_correct (x : Nat) : byteCount x = countBits 8 x := by
  have h := byteCount_small ⟨Nat.mod x 256, Nat.mod_lt x (by decide)⟩
  change Nat.mod (byteLut >>> (4 * Nat.mod (Nat.mod x 256) 256)) 16 = countBits 8 (Nat.mod x 256) at h
  rw [show Nat.mod (Nat.mod x 256) 256 = Nat.mod x 256 from Nat.mod_mod x 256] at h
  rw [← countBits_mod 8 x]
  exact h

theorem treeCount_correct (d x : Nat) :
    treeCount d x = countBits (2 ^ (d + 3)) x := by
  induction d generalizing x with
  | zero => exact byteCount_correct x
  | succ d ih =>
    rw [treeCount, ih, ih, countBits_mod]
    have hp : 2 ^ (d + 1 + 3) = 2 ^ (d + 3) + 2 ^ (d + 3) := by
      rw [show d + 1 + 3 = (d + 3) + 1 by omega, Nat.pow_succ]
      omega
    rw [hp, countBits_add]


end PackedSieve

-- PrimeBitmap

namespace PackedSieve

def fullMask (N : Nat) : Nat := 2 ^ (N + 1) - 1

def multipleMask (N p : Nat) : Nat :=
  ((2 ^ (p * (N / p + 1)) - 1) / (2 ^ p - 1)) ^^^ (2 ^ p)

def sieveStep (N bits p : Nat) : Nat :=
  bits &&& (fullMask N ^^^ multipleMask N p)

def primeBitmap (N : Nat) (ps : List Nat) : Nat :=
  ps.foldl (sieveStep N) (fullMask N ^^^ 3)

theorem initial_testBit (N j : Nat) (hN : 1 ≤ N) :
    Nat.testBit (fullMask N ^^^ 3) j = decide (2 ≤ j ∧ j ≤ N) := by
  change Nat.testBit ((2 ^ (N+1)-1) ^^^ (2 ^ 2-1)) j = _
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hj2 : j < 2
  · have hjN : j < N+1 := by omega
    have hn2 : ¬ 2 ≤ j := by omega
    simp [hj2, hjN, hn2]
  · have hj2' : 2 ≤ j := by omega
    by_cases hjN : j < N+1
    · have hjN' : j ≤ N := by omega
      simp [hj2, hjN, hj2', hjN']
    · have hjN' : ¬ j ≤ N := by omega
      simp [hj2, hjN, hj2', hjN']

theorem multipleMask_testBit (N p j : Nat) (hp : 0 < p) (hj : j ≤ N) :
    Nat.testBit (multipleMask N p) j = decide (p ∣ j ∧ p ≠ j) := by
  have hcut : j < p * (N / p + 1) := lt_of_le_of_lt hj (Nat.lt_mul_div_succ N hp)
  rw [multipleMask, Nat.testBit_xor, geometric_mask_testBit p _ j hp,
    Nat.testBit_two_pow]
  by_cases he : p = j
  · subst j
    simp [hcut]
  · by_cases hd : p ∣ j <;> simp [hcut, he, hd]

theorem sieveStep_testBit (N bits p j : Nat) (hp : 0 < p) (hj : j ≤ N) :
    Nat.testBit (sieveStep N bits p) j =
      (Nat.testBit bits j && decide (p ∣ j → p = j)) := by
  have hj' : j < N+1 := by omega
  rw [sieveStep, Nat.testBit_and, Nat.testBit_xor, fullMask,
    Nat.testBit_two_pow_sub_one, multipleMask_testBit N p j hp hj]
  by_cases hd : p ∣ j <;> by_cases he : p = j <;> simp [hj', hd, he]

theorem fold_sieve_testBit (N j : Nat) (hj : j ≤ N) (ps : List Nat)
    (hps : ∀ p ∈ ps, 0 < p) (bits : Nat) :
    Nat.testBit (ps.foldl (sieveStep N) bits) j =
      (Nat.testBit bits j && decide (∀ p ∈ ps, p ∣ j → p = j)) := by
  induction ps generalizing bits with
  | nil => simp
  | cons p ps ih =>
    have hp : 0 < p := hps p (by simp)
    have htail : ∀ q ∈ ps, 0 < q := fun q hq => hps q (by simp [hq])
    rw [List.foldl_cons, ih htail, sieveStep_testBit N bits p j hp hj]
    simp only [List.mem_cons, forall_eq_or_imp, Bool.decide_and, Bool.and_assoc]

theorem fold_sieve_zero (N j : Nat) (ps : List Nat) (bits : Nat)
    (hz : Nat.testBit bits j = false) :
    Nat.testBit (ps.foldl (sieveStep N) bits) j = false := by
  induction ps generalizing bits with
  | nil => exact hz
  | cons p ps ih =>
    rw [List.foldl_cons]
    apply ih
    simp [sieveStep, Nat.testBit_and, hz]

theorem sieve_property_iff_prime (N j : Nat) (ps : List Nat)
    (hj : j ≤ N) (hps : ∀ p ∈ ps, 2 ≤ p)
    (hcover : ∀ p, Nat.Prime p → p^2 ≤ N → p ∈ ps) :
    (2 ≤ j ∧ ∀ p ∈ ps, p ∣ j → p = j) ↔ Nat.Prime j := by
  constructor
  · rintro ⟨hj2, hdiv⟩
    by_contra hnp
    have hmprime : Nat.Prime j.minFac := Nat.minFac_prime (by omega)
    have hmsq : j.minFac^2 ≤ N := (Nat.minFac_sq_le_self (by omega) hnp).trans hj
    have hmeq : j.minFac = j := hdiv _ (hcover _ hmprime hmsq) (Nat.minFac_dvd j)
    exact hnp (hmeq ▸ hmprime)
  · intro hjprime
    refine ⟨hjprime.two_le, ?_⟩
    intro p hp hd
    rcases hjprime.eq_one_or_self_of_dvd p hd with h | h
    · have := hps p hp
      omega
    · exact h

theorem primeBitmap_testBit (N j : Nat) (ps : List Nat) (hN : 1 ≤ N)
    (hps : ∀ p ∈ ps, 2 ≤ p)
    (hcover : ∀ p, Nat.Prime p → p^2 ≤ N → p ∈ ps) :
    Nat.testBit (primeBitmap N ps) j = decide (j ≤ N ∧ Nat.Prime j) := by
  by_cases hj : j ≤ N
  · rw [primeBitmap, fold_sieve_testBit N j hj ps
      (fun p hp => by have := hps p hp; omega), initial_testBit N j hN]
    simp only [hj, and_true, true_and, ← Bool.decide_and]
    exact decide_eq_decide.mpr (sieve_property_iff_prime N j ps hj hps hcover)
  · have hz : Nat.testBit (fullMask N ^^^ 3) j = false := by
      rw [initial_testBit N j hN]
      simp [hj]
    rw [primeBitmap, fold_sieve_zero N j ps _ hz]
    simp [hj]

theorem countBits_eq_count (k x : Nat) :
    countBits k x = Nat.count (fun j => Nat.testBit x j = true) k := by
  induction k with
  | zero => simp [countBits]
  | succ k ih =>
    rw [countBits, Nat.count_succ, ih]
    cases h : Nat.testBit x k <;> simp [h]

theorem countBits_primeBitmap (N k : Nat) (ps : List Nat) (hN : 1 ≤ N)
    (hk : N+1 ≤ k) (hps : ∀ p ∈ ps, 2 ≤ p)
    (hcover : ∀ p, Nat.Prime p → p^2 ≤ N → p ∈ ps) :
    countBits k (primeBitmap N ps) = Nat.primeCounting N := by
  rw [countBits_eq_count, Nat.count_eq_card_filter_range]
  calc
    ((Finset.range k).filter (fun j => Nat.testBit (primeBitmap N ps) j = true)).card
        = (Nat.primesLE N).card := by
      apply congrArg Finset.card
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE,
        primeBitmap_testBit N j ps hN hps hcover, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hj, hp⟩
        exact ⟨hj, hp⟩
      · rintro ⟨hj, hp⟩
        exact ⟨by omega, hj, hp⟩
    _ = Nat.primeCounting N := Nat.primesLE_card_eq_primeCounting N

theorem treeCount_primeBitmap (N d : Nat) (ps : List Nat) (hN : 1 ≤ N)
    (hsize : N+1 ≤ 2^(d+3)) (hps : ∀ p ∈ ps, 2 ≤ p)
    (hcover : ∀ p, Nat.Prime p → p^2 ≤ N → p ∈ ps) :
    treeCount d (primeBitmap N ps) = Nat.primeCounting N := by
  rw [treeCount_correct]
  exact countBits_primeBitmap N _ ps hN hsize hps hcover


end PackedSieve

-- PrimeTable1000Mask


namespace PackedSieve

def primeTable1000 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

def listMask : List Nat → Nat
  | [] => 0
  | p :: ps => (2^p) ||| listMask ps

theorem listMask_testBit (ps : List Nat) (j : Nat) :
    Nat.testBit (listMask ps) j = decide (j ∈ ps) := by
  induction ps with
  | nil => simp [listMask]
  | cons p ps ih =>
    rw [listMask, Nat.testBit_or, Nat.testBit_two_pow, ih]
    simp only [List.mem_cons, Bool.decide_or, eq_comm]

def smallDivisors : List Nat := (List.range 32).filter (fun p => decide (2 ≤ p))

theorem smallDivisors_lower : ∀ p ∈ smallDivisors, 2 ≤ p := by
  intro p hp
  have h : p < 32 ∧ 2 ≤ p := by simpa [smallDivisors] using hp
  exact h.2

theorem smallDivisors_cover (p : Nat) (hp : Nat.Prime p) (hs : p^2 ≤ 1000) :
    p ∈ smallDivisors := by
  have hlt : p < 32 := by
    by_contra hn
    have hsq : 32^2 ≤ p^2 := Nat.pow_le_pow_left (by omega : 32 ≤ p) 2
    change 1024 ≤ p^2 at hsq
    omega
  simp [smallDivisors, hlt, hp.two_le]

theorem primeTable1000_mask :
    primeBitmap 1000 smallDivisors = listMask primeTable1000 := by
  decide +kernel

theorem primeTable1000_lower : ∀ p ∈ primeTable1000, 2 ≤ p := by
  simp [primeTable1000]

theorem primeTable1000_cover_bounded (p : Nat) (hle : p ≤ 1000) (hp : Nat.Prime p) :
    p ∈ primeTable1000 := by
  have hbit : Nat.testBit (primeBitmap 1000 smallDivisors) p = true := by
    rw [primeBitmap_testBit 1000 p smallDivisors (by decide)
      smallDivisors_lower smallDivisors_cover]
    simp [hle, hp]
  rw [primeTable1000_mask, listMask_testBit] at hbit
  exact of_decide_eq_true hbit

theorem primeTable1000_cover (p : Nat) (hp : Nat.Prime p) (hpsq : p^2 ≤ 1000000) :
    p ∈ primeTable1000 := by
  have hle : p ≤ 1000 := by
    by_contra hn
    have hge : 1001 ≤ p := by omega
    have hsq : 1001^2 ≤ p^2 := Nat.pow_le_pow_left hge 2
    change 1002001 ≤ p^2 at hsq
    omega
  exact primeTable1000_cover_bounded p hle hp


end PackedSieve

-- MillionPrimeCountMask


namespace PackedSieve

theorem table_tree_count_million :
    treeCount 17 (primeBitmap 1000000 primeTable1000) = 78498 := by
  decide +kernel

theorem primeCounting_million : Nat.primeCounting 1000000 = 78498 := by
  exact (treeCount_primeBitmap 1000000 17 primeTable1000 (by decide) (by decide)
    primeTable1000_lower primeTable1000_cover).symm.trans table_tree_count_million


end PackedSieve

#print axioms PackedSieve.primeCounting_million
