import Direct300.Schedule

namespace Direct300.S7325

def slice : Slice := ⟨25371649903, 25374957503, 85279103731, 85290747680, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206725 := by decide +kernel

def plan : Schedule 25371649903 25374957503 85279103731 85290747680 :=
  .leaf slice bounds.1

end Direct300.S7325
