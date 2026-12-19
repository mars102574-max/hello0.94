import Direct300.Schedule

namespace Direct300.S8357

def slice : Slice := ⟨28775215053, 28778503937, 97295659517, 97307303466, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205556 := by decide +kernel

def plan : Schedule 28775215053 28778503937 97295659517 97307303466 :=
  .leaf slice bounds.1

end Direct300.S8357
