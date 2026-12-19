import Direct300.Schedule

namespace Direct300.S4635

def slice : Slice := ⟨16391942083, 16395316318, 53956879829, 53968523781, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210890 := by decide +kernel

def plan : Schedule 16391942083 16395316318 53956879829 53968523781 :=
  .leaf slice bounds.1

end Direct300.S4635
