import Direct300.Schedule

namespace Direct300.S1514

def slice : Slice := ⟨5641753039, 5645302133, 17613085249, 17624730260, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221819 := by decide +kernel

def plan : Schedule 5641753039 5645302133 17613085249 17624730260 :=
  .leaf slice bounds.1

end Direct300.S1514
