import Direct300.Schedule

namespace Direct300.S8879

def slice : Slice := ⟨30489764892, 30493045241, 103373801110, 103385445057, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205022 := by decide +kernel

def plan : Schedule 30489764892 30493045241 103373801110 103385445057 :=
  .leaf slice bounds.1

end Direct300.S8879
