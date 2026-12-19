import Direct300.Schedule

namespace Direct300.S1515

def slice : Slice := ⟨5645302133, 5648851118, 17624730260, 17636375267, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221812 := by decide +kernel

def plan : Schedule 5645302133 5648851118 17624730260 17636375267 :=
  .leaf slice bounds.1

end Direct300.S1515
