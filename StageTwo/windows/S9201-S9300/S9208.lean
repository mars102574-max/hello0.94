import Direct300.Schedule

namespace Direct300.S9208

def slice : Slice := ⟨31568157339, 31571432585, 107204660461, 107216304412, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204703 := by decide +kernel

def plan : Schedule 31568157339 31571432585 107204660461 107216304412 :=
  .leaf slice bounds.1

end Direct300.S9208
