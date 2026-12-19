import Direct300.Schedule

namespace Direct300.S1884

def slice : Slice := ⟨6948109885, 6951623492, 21921738739, 21933383746, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219601 := by decide +kernel

def plan : Schedule 6948109885 6951623492 21921738739 21933383746 :=
  .leaf slice bounds.1

end Direct300.S1884
