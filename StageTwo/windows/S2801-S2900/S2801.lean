import Direct300.Schedule

namespace Direct300.S2801

def slice : Slice := ⟨10139346520, 10142797507, 32600212384, 32611857395, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215687 := by decide +kernel

def plan : Schedule 10139346520 10142797507 32600212384 32611857395 :=
  .leaf slice bounds.1

end Direct300.S2801
