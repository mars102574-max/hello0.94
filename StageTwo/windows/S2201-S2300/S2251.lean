import Direct300.Schedule

namespace Direct300.S2251

def slice : Slice := ⟨8232242776, 8235728007, 26195457199, 26207102208, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217827 := by decide +kernel

def plan : Schedule 8232242776 8235728007 26195457199 26207102208 :=
  .leaf slice bounds.1

end Direct300.S2251
