import Direct300.Schedule

namespace Direct300.S8534

def slice : Slice := ⟨29357086294, 29360372221, 99356638563, 99368282512, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205371 := by decide +kernel

def plan : Schedule 29357086294 29360372221 99356638563 99368282512 :=
  .leaf slice bounds.1

end Direct300.S8534
