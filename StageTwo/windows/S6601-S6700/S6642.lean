import Direct300.Schedule

namespace Direct300.S6642

def slice : Slice := ⟨23107844210, 23111165844, 77326286289, 77337930237, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207603 := by decide +kernel

def plan : Schedule 23107844210 23111165844 77326286289 77337930237 :=
  .leaf slice bounds.1

end Direct300.S6642
