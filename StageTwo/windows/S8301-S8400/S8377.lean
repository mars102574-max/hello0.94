import Direct300.Schedule

namespace Direct300.S8377

def slice : Slice := ⟨28840989523, 28844278070, 97528538504, 97540182456, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205535 := by decide +kernel

def plan : Schedule 28840989523 28844278070 97528538504 97540182456 :=
  .leaf slice bounds.1

end Direct300.S8377
