import Direct300.Schedule

namespace Direct300.S5931

def slice : Slice := ⟨20740450549, 20743788563, 69047438258, 69059082210, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208626 := by decide +kernel

def plan : Schedule 20740450549 20743788563 69047438258 69059082210 :=
  .leaf slice bounds.1

end Direct300.S5931
