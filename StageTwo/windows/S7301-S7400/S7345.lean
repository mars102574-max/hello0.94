import Direct300.Schedule

namespace Direct300.S7345

def slice : Slice := ⟨25437798205, 25441105416, 85511982721, 85523626670, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206701 := by decide +kernel

def plan : Schedule 25437798205 25441105416 85511982721 85523626670 :=
  .leaf slice bounds.1

end Direct300.S7345
