import Direct300.Schedule

namespace Direct300.S6422

def slice : Slice := ⟨22376551331, 22379877822, 74764617417, 74776261368, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207906 := by decide +kernel

def plan : Schedule 22376551331 22379877822 74764617417 74776261368 :=
  .leaf slice bounds.1

end Direct300.S6422
