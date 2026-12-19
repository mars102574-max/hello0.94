import Direct300.Schedule

namespace Direct300.S7228

def slice : Slice := ⟨25050719596, 25054029100, 84149640640, 84161284587, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206844 := by decide +kernel

def plan : Schedule 25050719596 25054029100 84149640640 84161284587 :=
  .leaf slice bounds.1

end Direct300.S7228
