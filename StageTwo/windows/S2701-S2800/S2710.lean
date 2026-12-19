import Direct300.Schedule

namespace Direct300.S2710

def slice : Slice := ⟨9825072108, 9828528226, 31540516527, 31552161538, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216008 := by decide +kernel

def plan : Schedule 9825072108 9828528226 31540516527 31552161538 :=
  .leaf slice bounds.1

end Direct300.S2710
