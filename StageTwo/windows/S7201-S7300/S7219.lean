import Direct300.Schedule

namespace Direct300.S7219

def slice : Slice := ⟨25020933164, 25024242846, 84044845095, 84056489042, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206856 := by decide +kernel

def plan : Schedule 25020933164 25024242846 84044845095 84056489042 :=
  .leaf slice bounds.1

end Direct300.S7219
