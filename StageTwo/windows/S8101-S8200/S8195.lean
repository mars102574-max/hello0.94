import Direct300.Schedule

namespace Direct300.S8195

def slice : Slice := ⟨28242191181, 28245482832, 95409339713, 95420983664, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205729 := by decide +kernel

def plan : Schedule 28242191181 28245482832 95409339713 95420983664 :=
  .leaf slice bounds.1

end Direct300.S8195
