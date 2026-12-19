import Direct300.Schedule

namespace Direct300.S4979

def slice : Slice := ⟨17550837702, 17554201340, 57962398426, 57974042377, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210228 := by decide +kernel

def plan : Schedule 17550837702 17554201340 57962398426 57974042377 :=
  .leaf slice bounds.1

end Direct300.S4979
