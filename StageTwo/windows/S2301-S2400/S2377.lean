import Direct300.Schedule

namespace Direct300.S2377

def slice : Slice := ⟨8670839403, 8674316040, 27662728386, 27674373397, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217290 := by decide +kernel

def plan : Schedule 8670839403 8674316040 27662728386 27674373397 :=
  .leaf slice bounds.1

end Direct300.S2377
