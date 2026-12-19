import Direct300.Schedule

namespace Direct300.S8457

def slice : Slice := ⟨29104020158, 29107307363, 98460054459, 98471698408, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205451 := by decide +kernel

def plan : Schedule 29104020158 29107307363 98460054459 98471698408 :=
  .leaf slice bounds.1

end Direct300.S8457
