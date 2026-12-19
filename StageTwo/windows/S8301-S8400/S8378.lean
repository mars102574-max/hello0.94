import Direct300.Schedule

namespace Direct300.S8378

def slice : Slice := ⟨28844278070, 28847566599, 97540182456, 97551826404, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205534 := by decide +kernel

def plan : Schedule 28844278070 28847566599 97540182456 97551826404 :=
  .leaf slice bounds.1

end Direct300.S8378
