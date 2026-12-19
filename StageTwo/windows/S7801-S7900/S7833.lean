import Direct300.Schedule

namespace Direct300.S7833

def slice : Slice := ⟨27049461142, 27052759195, 91194230029, 91205873979, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206129 := by decide +kernel

def plan : Schedule 27049461142 27052759195 91194230029 91205873979 :=
  .leaf slice bounds.1

end Direct300.S7833
