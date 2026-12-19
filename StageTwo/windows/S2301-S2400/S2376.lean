import Direct300.Schedule

namespace Direct300.S2376

def slice : Slice := ⟨8667362700, 8670839403, 27651083378, 27662728386, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217294 := by decide +kernel

def plan : Schedule 8667362700 8670839403 27651083378 27662728386 :=
  .leaf slice bounds.1

end Direct300.S2376
