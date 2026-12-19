import Direct300.Schedule

namespace Direct300.S8841

def slice : Slice := ⟨30365099862, 30368380815, 102931331030, 102942974981, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205060 := by decide +kernel

def plan : Schedule 30365099862 30368380815 102931331030 102942974981 :=
  .leaf slice bounds.1

end Direct300.S8841
