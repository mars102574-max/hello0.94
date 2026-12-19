import Direct300.Schedule

namespace Direct300.S7840

def slice : Slice := ⟨27072547132, 27075845058, 91275737677, 91287381626, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206121 := by decide +kernel

def plan : Schedule 27072547132 27075845058 91275737677 91287381626 :=
  .leaf slice bounds.1

end Direct300.S7840
