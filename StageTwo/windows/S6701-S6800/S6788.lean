import Direct300.Schedule

namespace Direct300.S6788

def slice : Slice := ⟨23592575135, 23595893641, 79026302902, 79037946849, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207407 := by decide +kernel

def plan : Schedule 23592575135 23595893641 79026302902 79037946849 :=
  .leaf slice bounds.1

end Direct300.S6788
