import Direct300.Schedule

namespace Direct300.S6986

def slice : Slice := ⟨24249230797, 24252545177, 81331804881, 81343448832, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207149 := by decide +kernel

def plan : Schedule 24249230797 24252545177 81331804881 81343448832 :=
  .leaf slice bounds.1

end Direct300.S6986
