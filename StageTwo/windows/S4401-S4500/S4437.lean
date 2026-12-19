import Direct300.Schedule

namespace Direct300.S4437

def slice : Slice := ⟨15723202700, 15726583427, 51651377849, 51663021796, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211296 := by decide +kernel

def plan : Schedule 15723202700 15726583427 51651377849 51663021796 :=
  .leaf slice bounds.1

end Direct300.S4437
