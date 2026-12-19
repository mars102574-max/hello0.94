import Direct300.Schedule

namespace Direct300.S4985

def slice : Slice := ⟨17571019084, 17574382544, 58032262123, 58043906073, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210217 := by decide +kernel

def plan : Schedule 17571019084 17574382544 58032262123 58043906073 :=
  .leaf slice bounds.1

end Direct300.S4985
