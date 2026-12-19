import Direct300.Schedule

namespace Direct300.S8496

def slice : Slice := ⟨29232208813, 29235495369, 98914168485, 98925812434, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205410 := by decide +kernel

def plan : Schedule 29232208813 29235495369 98914168485 98925812434 :=
  .leaf slice bounds.1

end Direct300.S8496
