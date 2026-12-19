import Direct300.Schedule

namespace Direct300.S3460

def slice : Slice := ⟨12402451369, 12405869877, 40274273598, 40285918609, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213657 := by decide +kernel

def plan : Schedule 12402451369 12405869877 40274273598 40285918609 :=
  .leaf slice bounds.1

end Direct300.S3460
