import Direct300.Schedule

namespace Direct300.S8158

def slice : Slice := ⟨28120387961, 28123680252, 94978513585, 94990157536, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205769 := by decide +kernel

def plan : Schedule 28120387961 28123680252 94978513585 94990157536 :=
  .leaf slice bounds.1

end Direct300.S8158
