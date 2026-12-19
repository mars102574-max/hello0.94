import Direct300.Schedule

namespace Direct300.S8356

def slice : Slice := ⟨28771926153, 28775215053, 97284015570, 97295659517, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205557 := by decide +kernel

def plan : Schedule 28771926153 28775215053 97284015570 97295659517 :=
  .leaf slice bounds.1

end Direct300.S8356
