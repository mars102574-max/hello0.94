import Direct300.Schedule

namespace Direct300.S0016

def slice : Slice := ⟨72836169, 77345482, 176965298, 188660732, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 281833 := by decide +kernel

def plan : Schedule 72836169 77345482 176965298 188660732 :=
  .leaf slice bounds.1

end Direct300.S0016
