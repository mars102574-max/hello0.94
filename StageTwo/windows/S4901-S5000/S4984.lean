import Direct300.Schedule

namespace Direct300.S4984

def slice : Slice := ⟨17567655594, 17571019084, 58020618173, 58032262123, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210219 := by decide +kernel

def plan : Schedule 17567655594 17571019084 58020618173 58032262123 :=
  .leaf slice bounds.1

end Direct300.S4984
