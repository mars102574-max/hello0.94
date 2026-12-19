import Direct300.Schedule

namespace Direct300.S1883

def slice : Slice := ⟨6944596192, 6948109885, 21910093728, 21921738739, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219606 := by decide +kernel

def plan : Schedule 6944596192 6948109885 21910093728 21921738739 :=
  .leaf slice bounds.1

end Direct300.S1883
