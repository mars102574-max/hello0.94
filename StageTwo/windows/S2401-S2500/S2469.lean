import Direct300.Schedule

namespace Direct300.S2469

def slice : Slice := ⟨8990416582, 8993887252, 28734069253, 28745714265, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216917 := by decide +kernel

def plan : Schedule 8990416582 8993887252 28734069253 28745714265 :=
  .leaf slice bounds.1

end Direct300.S2469
