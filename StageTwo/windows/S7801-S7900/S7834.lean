import Direct300.Schedule

namespace Direct300.S7834

def slice : Slice := ⟨27052759195, 27056057230, 91205873979, 91217517929, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206128 := by decide +kernel

def plan : Schedule 27052759195 27056057230 91205873979 91217517929 :=
  .leaf slice bounds.1

end Direct300.S7834
