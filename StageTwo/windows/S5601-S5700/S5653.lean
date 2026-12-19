import Direct300.Schedule

namespace Direct300.S5653

def slice : Slice := ⟨19811515790, 19814860797, 65810420323, 65822064275, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209063 := by decide +kernel

def plan : Schedule 19811515790 19814860797 65810420323 65822064275 :=
  .leaf slice bounds.1

end Direct300.S5653
