import Direct300.Schedule

namespace Direct300.S8405

def slice : Slice := ⟨28933062459, 28936350534, 97854569090, 97866213037, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205505 := by decide +kernel

def plan : Schedule 28933062459 28936350534 97854569090 97866213037 :=
  .leaf slice bounds.1

end Direct300.S8405
