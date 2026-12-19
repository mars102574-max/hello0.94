import Direct300.Schedule

namespace Direct300.S7869

def slice : Slice := ⟨27168179644, 27171477046, 91613412208, 91625056157, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206088 := by decide +kernel

def plan : Schedule 27168179644 27171477046 91613412208 91625056157 :=
  .leaf slice bounds.1

end Direct300.S7869
