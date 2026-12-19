import Direct300.Schedule

namespace Direct300.S6776

def slice : Slice := ⟨23552751405, 23556070165, 78886575509, 78898219456, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207423 := by decide +kernel

def plan : Schedule 23552751405 23556070165 78886575509 78898219456 :=
  .leaf slice bounds.1

end Direct300.S6776
