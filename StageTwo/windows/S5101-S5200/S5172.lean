import Direct300.Schedule

namespace Direct300.S5172

def slice : Slice := ⟨18199478227, 18202836262, 60209680661, 60221324610, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209878 := by decide +kernel

def plan : Schedule 18199478227 18202836262 60209680661 60221324610 :=
  .leaf slice bounds.1

end Direct300.S5172
