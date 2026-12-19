import Direct300.Schedule

namespace Direct300.S5315

def slice : Slice := ⟨18679391397, 18682745426, 61874765427, 61886409377, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209627 := by decide +kernel

def plan : Schedule 18679391397 18682745426 61874765427 61886409377 :=
  .leaf slice bounds.1

end Direct300.S5315
