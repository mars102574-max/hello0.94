import Direct300.Schedule

namespace Direct300.S5851

def slice : Slice := ⟨20473329678, 20476669667, 68115922306, 68127566258, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208750 := by decide +kernel

def plan : Schedule 20473329678 20476669667 68115922306 68127566258 :=
  .leaf slice bounds.1

end Direct300.S5851
