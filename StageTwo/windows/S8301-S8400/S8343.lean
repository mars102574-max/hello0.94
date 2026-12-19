import Direct300.Schedule

namespace Direct300.S8343

def slice : Slice := ⟨28729168903, 28732458024, 97132644224, 97144288175, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205571 := by decide +kernel

def plan : Schedule 28729168903 28732458024 97132644224 97144288175 :=
  .leaf slice bounds.1

end Direct300.S8343
