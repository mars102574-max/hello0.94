import Direct300.Schedule

namespace Direct300.S1907

def slice : Slice := ⟨7028901367, 7032413026, 22189573954, 22201218965, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219479 := by decide +kernel

def plan : Schedule 7028901367 7032413026 22189573954 22201218965 :=
  .leaf slice bounds.1

end Direct300.S1907
