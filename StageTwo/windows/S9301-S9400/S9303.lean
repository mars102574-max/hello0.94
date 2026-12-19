import Direct300.Schedule

namespace Direct300.S9303

def slice : Slice := ⟨31879238001, 31882511809, 108310835658, 108322479605, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204613 := by decide +kernel

def plan : Schedule 31879238001 31882511809 108310835658 108322479605 :=
  .leaf slice bounds.1

end Direct300.S9303
