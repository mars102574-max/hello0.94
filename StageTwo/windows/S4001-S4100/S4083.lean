import Direct300.Schedule

namespace Direct300.S4083

def slice : Slice := ⟨14524161975, 14527555447, 47529114473, 47540759479, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212092 := by decide +kernel

def plan : Schedule 14524161975 14527555447 47529114473 47540759479 :=
  .leaf slice bounds.1

end Direct300.S4083
