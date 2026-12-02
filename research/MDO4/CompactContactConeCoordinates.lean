import MDO4.BlockGapCoordinates

/-! Integer masks for the canonical ordinary and exceptional gap coordinates. -/
namespace OMA.MDO4.CompactContactConeCoordinates

open scoped Matrix

private def masks : Fin 13 → ℕ :=
  ![0xc3,0x14021,0xa00005,0x3f,0x30c003,0x280861,0x5145,0x300c,0x300c00,0x50000a,0x21840,0xa28,0x145000]

def ordinaryInt (i : Fin 13) (p : Fin 24) : ℤ :=
  if (masks i).testBit p.val then 1 else 0

def exceptionalInt (p : Fin 24) : ℤ := ((0x50011401456 >>> (2*p.val)) &&& 3 : ℕ)

theorem ordinary_eq (i : Fin 13) (p : Fin 24) :
    ordinaryInt i p = BlockGapCoordinates.ordinaryInt i p := by
  revert i p
  decide +kernel

theorem exceptional_eq (p : Fin 24) : exceptionalInt p = BlockGapCoordinates.exceptionalInt p := by
  revert p
  decide +kernel

end OMA.MDO4.CompactContactConeCoordinates
