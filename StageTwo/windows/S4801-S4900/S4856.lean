import Direct300.Schedule

namespace Direct300.S4856

def slice : Slice := ⟨17136882212, 17140249545, 56530192648, 56541836599, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210459 := by decide +kernel

def plan : Schedule 17136882212 17140249545 56530192648 56541836599 :=
  .leaf slice bounds.1

end Direct300.S4856
