import Direct300.Schedule

namespace Direct300.S8344

def slice : Slice := ⟨28732458024, 28735747128, 97144288175, 97155932126, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205569 := by decide +kernel

def plan : Schedule 28732458024 28735747128 97144288175 97155932126 :=
  .leaf slice bounds.1

end Direct300.S8344
