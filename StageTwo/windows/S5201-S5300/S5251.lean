import Direct300.Schedule

namespace Direct300.S5251

def slice : Slice := ⟨18464675880, 18468031687, 61129552663, 61141196611, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209738 := by decide +kernel

def plan : Schedule 18464675880 18468031687 61129552663 61141196611 :=
  .leaf slice bounds.1

end Direct300.S5251
