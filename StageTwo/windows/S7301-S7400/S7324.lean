import Direct300.Schedule

namespace Direct300.S7324

def slice : Slice := ⟨25368342284, 25371649903, 85267459782, 85279103731, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206727 := by decide +kernel

def plan : Schedule 25368342284 25371649903 85267459782 85279103731 :=
  .leaf slice bounds.1

end Direct300.S7324
