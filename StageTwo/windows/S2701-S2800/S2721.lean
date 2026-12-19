import Direct300.Schedule

namespace Direct300.S2721

def slice : Slice := ⟨9863086251, 9866541739, 31668611628, 31680256639, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215968 := by decide +kernel

def plan : Schedule 9863086251 9866541739 31668611628 31680256639 :=
  .leaf slice bounds.1

end Direct300.S2721
