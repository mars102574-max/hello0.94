import Direct300.Schedule

namespace Direct300.S8362

def slice : Slice := ⟨28791659304, 28794948103, 97353879266, 97365523213, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205550 := by decide +kernel

def plan : Schedule 28791659304 28794948103 97353879266 97365523213 :=
  .leaf slice bounds.1

end Direct300.S8362
