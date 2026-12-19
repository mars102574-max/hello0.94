import Direct300.Schedule

namespace Direct300.S9374

def slice : Slice := ⟨32111641123, 32114913867, 109137556065, 109149200012, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204547 := by decide +kernel

def plan : Schedule 32111641123 32114913867 109137556065 109149200012 :=
  .leaf slice bounds.1

end Direct300.S9374
