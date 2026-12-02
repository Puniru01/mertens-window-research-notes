import PrimeCountMillion
import PiStarByteBatchSixteen

namespace MertensWindow.StarBitmapCheck

open PackedSieve PiStarProbe

theorem low_bits :
    Nat.mod (treeBits primeRanks 1048576) (2^1000001) =
      primeBitmap 1000000 primeTable1000 := by
  decide +kernel

theorem truncated_bit (j : Nat) :
    (Nat.mod (treeBits primeRanks 1048576) (2^1000001)).testBit j =
      decide (j ≤ 1000000 ∧ Nat.Prime j) :=
  (congrArg (fun bits : Nat => bits.testBit j) low_bits).trans
    (primeBitmap_testBit 1000000 j primeTable1000 (by decide)
      primeTable1000_lower primeTable1000_cover)

#print axioms low_bits
#print axioms truncated_bit

end MertensWindow.StarBitmapCheck
