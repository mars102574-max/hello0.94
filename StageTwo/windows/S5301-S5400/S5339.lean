import Direct300.Schedule

namespace Direct300.S5339

def slice : Slice := ⟨18759880480, 18763233847, 62154220213, 62165864160, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209586 := by decide +kernel

def plan : Schedule 18759880480 18763233847 62154220213 62165864160 :=
  .leaf slice bounds.1

end Direct300.S5339
