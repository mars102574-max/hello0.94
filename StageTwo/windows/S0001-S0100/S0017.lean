import Direct300.Schedule

namespace Direct300.S0017

def slice : Slice := ⟨77345482, 81838738, 188660732, 200356166, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 280829 := by decide +kernel

def plan : Schedule 77345482 81838738 188660732 200356166 :=
  .leaf slice bounds.1

end Direct300.S0017
