import Direct300.Schedule

namespace Direct300.S8440

def slice : Slice := ⟨29048135119, 29051422607, 98262107320, 98273751266, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205468 := by decide +kernel

def plan : Schedule 29048135119 29051422607 98262107320 98273751266 :=
  .leaf slice bounds.1

end Direct300.S8440
